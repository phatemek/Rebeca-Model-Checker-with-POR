package org.rebecalang.rmc;

import java.util.*;

import org.rebecalang.compiler.modelcompiler.corerebeca.CoreRebecaTypeSystem;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.*;

/**
 * ERDG-based safety analysis for Aria's partial order reduction (--aria).
 *
 * An msgsrv M is safe iff it has no Shared Destination Interference with any
 * other msgsrv M' in the model.  Three conditions must ALL hold for interference:
 *   1. Shared destination: both M and M' send to some common target r_k.
 *   2. Causal independence: neither M causally triggers M' nor M' triggers M.
 *   3. Shared Variable Interference at r_k: the msgsrvs they invoke at r_k
 *      access a common state variable with at least one write.
 *
 * Causal triggering (M => M'): M is the sole activator of M', i.e. no msgsrv
 * other than M ever sends to M'. Transitively closed.
 *
 * Output uses PORSafetyAnalyzer.Result so the same Velocity context keys
 * ($safeActionsTable, $maxMsgIdPlusOne) work unchanged in the C++ templates.
 */
public class ERDGSafetyAnalyzer {

    // ── flat key encoding ─────────────────────────────────────────────────────
    // We represent (instanceIdx, msgId) as a single int to use in maps/sets.
    // msgId fits in three digits for any realistic model.
    private static final int SLOT = 1000;

    private static int key(int instanceIdx, int msgId) {
        return instanceIdx * SLOT + msgId;
    }

    private static int instanceOf(int k) { return k / SLOT; }
    private static int msgIdOf(int k)    { return k % SLOT; }

    // ── model-level index structures ──────────────────────────────────────────

    private static class ModelIndex {
        final List<String>                       instanceNames;
        final Map<String, Integer>               instanceIndex;
        final Map<String, String>                instanceTypeName;
        final Map<String, ReactiveClassDeclaration> typeToRcd;
        final Map<String, List<String>>          fullKnownRebecNames;
        final Map<String, List<String>>          instanceBindings;
        final Map<String, Integer>               startMsgId;
        final int                                maxMsgId;
        final int                                instanceCount;

        ModelIndex(RebecaModel model) {
            List<MainRebecDefinition>    mainDefs = model.getRebecaCode().getMainDeclaration().getMainRebecDefinition();
            List<ReactiveClassDeclaration> rcds   = model.getRebecaCode().getReactiveClassDeclaration();

            instanceNames    = new ArrayList<>();
            instanceIndex    = new HashMap<>();
            instanceTypeName = new HashMap<>();
            int idx = 0;
            for (MainRebecDefinition mrd : mainDefs) {
                instanceNames.add(mrd.getName());
                instanceIndex.put(mrd.getName(), idx++);
                instanceTypeName.put(mrd.getName(), mrd.getType().getTypeName());
            }
            instanceCount = instanceNames.size();

            typeToRcd = new HashMap<>();
            for (ReactiveClassDeclaration rcd : rcds)
                typeToRcd.put(rcd.getName(), rcd);

            fullKnownRebecNames = new HashMap<>();
            for (ReactiveClassDeclaration rcd : rcds)
                fullKnownRebecNames.put(rcd.getName(), collectFullKnownRebecNames(rcd, typeToRcd));

            instanceBindings = new HashMap<>();
            for (MainRebecDefinition mrd : mainDefs) {
                List<String> bindings = new ArrayList<>();
                for (Expression e : mrd.getBindings())
                    bindings.add(e instanceof TermPrimary ? ((TermPrimary) e).getName() : null);
                instanceBindings.put(mrd.getName(), bindings);
            }

            startMsgId = new HashMap<>();
            for (ReactiveClassDeclaration rcd : rcds)
                startMsgId.put(rcd.getName(), computeMsgIdBase(rcd, typeToRcd));

            int max = 0;
            for (ReactiveClassDeclaration rcd : rcds) {
                int last = startMsgId.get(rcd.getName()) + rcd.getMsgsrvs().size() - 1;
                if (last > max) max = last;
            }
            maxMsgId = max;
        }
    }

    // ── ERDG send graph ───────────────────────────────────────────────────────

    private static class SendGraph {
        // targets.get(srcKey) = list of dstKeys that src sends to
        final Map<Integer, List<Integer>> targets  = new HashMap<>();
        // senders.get(dstKey) = set of srcKeys that send to dst
        final Map<Integer, Set<Integer>>  senders  = new HashMap<>();
        // keys where the target could not be fully resolved
        final Set<Integer>                unknown  = new HashSet<>();
    }

    private static SendGraph buildSendGraph(ModelIndex idx) {
        SendGraph g = new SendGraph();

        for (String instName : idx.instanceNames) {
            int instIdx     = idx.instanceIndex.get(instName);
            String typeName = idx.instanceTypeName.get(instName);
            ReactiveClassDeclaration rcd = idx.typeToRcd.get(typeName);
            if (rcd == null) continue;
            List<String> krNames  = idx.fullKnownRebecNames.get(typeName);
            List<String> bindings = idx.instanceBindings.get(instName);

            for (ReactiveClassDeclaration ancestor : inheritanceChain(rcd, idx.typeToRcd)) {
                int base = idx.startMsgId.get(ancestor.getName());
                List<MsgsrvDeclaration> msgsrvs = ancestor.getMsgsrvs();
                for (int mi = 0; mi < msgsrvs.size(); mi++) {
                    int srcKey = key(instIdx, base + mi);
                    g.targets.put(srcKey, new ArrayList<>());

                    List<DotPrimary> sends = new ArrayList<>();
                    if (msgsrvs.get(mi).getBlock() != null)
                        collectSends(msgsrvs.get(mi).getBlock(), sends);

                    for (DotPrimary send : sends)
                        resolveSend(send, srcKey, instName, krNames, bindings, idx, g);
                }
            }
        }
        return g;
    }

    private static void resolveSend(DotPrimary send, int srcKey,
            String senderInst, List<String> krNames, List<String> bindings,
            ModelIndex idx, SendGraph g) {

        String targetInst = resolveTargetInstance(send.getLeft(), senderInst, krNames, bindings);
        String targetMsg  = send.getRight() instanceof TermPrimary
                ? ((TermPrimary) send.getRight()).getName() : null;

        if (targetInst == null || targetMsg == null) {
            markUnknown(srcKey, idx, g);
            return;
        }
        Integer targetInstIdx = idx.instanceIndex.get(targetInst);
        if (targetInstIdx == null) {
            markUnknown(srcKey, idx, g);
            return;
        }
        String targetType = idx.instanceTypeName.get(targetInst);
        Integer dstMsgId  = resolveMessageId(targetMsg, targetType, idx);
        if (dstMsgId == null) {
            markUnknown(srcKey, idx, g);
            return;
        }

        int dstKey = key(targetInstIdx, dstMsgId);
        g.targets.get(srcKey).add(dstKey);
        g.senders.computeIfAbsent(dstKey, k -> new HashSet<>()).add(srcKey);
    }

    private static void markUnknown(int srcKey, ModelIndex idx, SendGraph g) {
        g.unknown.add(srcKey);
        // conservative: treat this key as sending to every possible destination
        for (int i = 0; i < idx.instanceCount; i++)
            for (int dMsgId = 1; dMsgId <= idx.maxMsgId; dMsgId++)
                g.senders.computeIfAbsent(key(i, dMsgId), k -> new HashSet<>()).add(srcKey);
    }

    // ── causal triggering ─────────────────────────────────────────────────────

    /**
     * Returns the transitive causal-triggering relation.
     * triggers.get(srcKey) = set of dstKeys that srcKey causally triggers.
     *
     * Direct: srcKey causally triggers dstKey iff srcKey is the SOLE sender of dstKey.
     * Transitive: src => mid => dst implies src => dst (if all intermediate links
     * are also sole-sender).
     */
    private static Map<Integer, Set<Integer>> computeCausalTriggering(SendGraph g) {
        // Direct sole-sender edges — only explicit (non-unknown) senders count.
        // Unknown actions are added to every g.senders entry by markUnknown as a
        // conservative guard for the shared-destination check; they must not
        // establish spurious causal edges (e.g. making a.ticketIssued appear to
        // be the sole sender of c*.try just because c*.try has no msgsrv senders).
        Map<Integer, Set<Integer>> direct = new HashMap<>();
        for (Map.Entry<Integer, Set<Integer>> e : g.senders.entrySet()) {
            int dstKey = e.getKey();
            Set<Integer> srcSet = e.getValue();
            // Count only non-unknown senders
            List<Integer> explicit = new ArrayList<>();
            for (int s : srcSet)
                if (!g.unknown.contains(s)) explicit.add(s);
            if (explicit.size() == 1) {
                direct.computeIfAbsent(explicit.get(0), k -> new HashSet<>()).add(dstKey);
            }
        }

        // Transitive closure (BFS per source)
        Map<Integer, Set<Integer>> closure = new HashMap<>();
        for (int srcKey : direct.keySet()) {
            Set<Integer> reachable = new HashSet<>();
            Queue<Integer> queue = new LinkedList<>(direct.get(srcKey));
            while (!queue.isEmpty()) {
                int cur = queue.poll();
                if (reachable.add(cur)) {
                    Set<Integer> next = direct.get(cur);
                    if (next != null) queue.addAll(next);
                }
            }
            closure.put(srcKey, reachable);
        }
        return closure;
    }

    // ── shared variable interference ──────────────────────────────────────────

    /**
     * Returns svi.get(typeName).get(msgId) = set of msgIds that conflict with it
     * within the same reactive class (shared state variable, at least one write).
     */
    private static Map<String, Map<Integer, Set<Integer>>> computeSharedVariableInterference(ModelIndex idx) {
        Map<String, Map<Integer, Set<Integer>>> result = new HashMap<>();

        for (ReactiveClassDeclaration rcd : idx.typeToRcd.values()) {
            String typeName = rcd.getName();
            Set<String> stateVars = collectAllStateVarNames(rcd, idx.typeToRcd);

            // Collect read/write sets per msgId across full inheritance chain
            Map<Integer, Set<String>> writesByMsgId = new HashMap<>();
            Map<Integer, Set<String>> readsByMsgId  = new HashMap<>();
            for (ReactiveClassDeclaration ancestor : inheritanceChain(rcd, idx.typeToRcd)) {
                int base = idx.startMsgId.get(ancestor.getName());
                List<MsgsrvDeclaration> ms = ancestor.getMsgsrvs();
                for (int i = 0; i < ms.size(); i++) {
                    int msgId = base + i;
                    Set<String> w = new HashSet<>(), r = new HashSet<>();
                    if (ms.get(i).getBlock() != null)
                        collectVarAccesses(ms.get(i).getBlock(), stateVars, w, r);
                    writesByMsgId.put(msgId, w);
                    readsByMsgId.put(msgId, r);
                }
            }

            // Build conflict pairs
            Map<Integer, Set<Integer>> conflicts = new HashMap<>();
            List<Integer> msgIds = new ArrayList<>(writesByMsgId.keySet());
            for (int i = 0; i < msgIds.size(); i++) {
                for (int j = 0; j < msgIds.size(); j++) {
                    if (i == j) continue;
                    int mi = msgIds.get(i), mj = msgIds.get(j);
                    if (haveSharedVariableInterference(
                            writesByMsgId.get(mi), readsByMsgId.get(mi),
                            writesByMsgId.get(mj), readsByMsgId.get(mj))) {
                        conflicts.computeIfAbsent(mi, k -> new HashSet<>()).add(mj);
                    }
                }
            }
            result.put(typeName, conflicts);
        }
        return result;
    }

    private static boolean haveSharedVariableInterference(
            Set<String> wi, Set<String> ri, Set<String> wj, Set<String> rj) {
        return intersects(wi, wj) || intersects(wi, rj) || intersects(wj, ri);
    }

    private static boolean intersects(Set<String> a, Set<String> b) {
        if (a == null || b == null || a.isEmpty() || b.isEmpty()) return false;
        for (String v : a) if (b.contains(v)) return true;
        return false;
    }

    // ── shared destination interference & safety ──────────────────────────────

    /**
     * Checks whether (srcKeyI, srcKeyJ) are in Shared Destination Interference:
     *   1. They share a common destination dstKey.
     *   2. They are causally independent (neither triggers the other).
     *   3. The msgsrvs they invoke at dstKey have Shared Variable Interference.
     */
    private static boolean inSharedDestinationInterference(
            int srcKeyI, int srcKeyJ,
            SendGraph g,
            Map<Integer, Set<Integer>> causal,
            Map<String, Map<Integer, Set<Integer>>> svi,
            ModelIndex idx) {

        List<Integer> targetsI = g.targets.getOrDefault(srcKeyI, Collections.emptyList());
        List<Integer> targetsJ = g.targets.getOrDefault(srcKeyJ, Collections.emptyList());
        // If srcKeyJ is unknown we don't know its targets, so conservatively assume
        // it might send to any destination that srcKeyI sends to (condition 1 passes),
        // and that SVI exists there (condition 3 passes). If srcKeyI has no sends the
        // loop body never executes and the method correctly returns false.
        boolean jIsUnknown = g.unknown.contains(srcKeyJ);

        for (int dstKey : targetsI) {
            // Condition 1: shared destination
            if (!jIsUnknown && !targetsJ.contains(dstKey)) continue;

            // Condition 2: must be causally independent
            if (causallDependent(srcKeyI, srcKeyJ, causal)) continue;

            // Condition 3: SVI at destination (assume worst-case when srcKeyJ is unknown)
            if (jIsUnknown || haveConflictingTargetMsgsrvs(srcKeyI, srcKeyJ, dstKey, targetsI, targetsJ, svi, idx))
                return true;
        }
        return false;
    }

    private static boolean causallDependent(int a, int b, Map<Integer, Set<Integer>> causal) {
        Set<Integer> fromA = causal.getOrDefault(a, Collections.emptySet());
        Set<Integer> fromB = causal.getOrDefault(b, Collections.emptySet());
        return fromA.contains(b) || fromB.contains(a);
    }

    /**
     * Returns true if the msgsrvs invoked at dstKey by srcKeyI and srcKeyJ have SVI.
     * Both sources send to the same dstKey; we check all (msgIdI, msgIdJ) pairs
     * where both land at the same destination instance.
     */
    private static boolean haveConflictingTargetMsgsrvs(
            int srcKeyI, int srcKeyJ, int sharedDst,
            List<Integer> targetsI, List<Integer> targetsJ,
            Map<String, Map<Integer, Set<Integer>>> svi,
            ModelIndex idx) {

        int dstInstIdx  = instanceOf(sharedDst);
        int dstMsgIdI   = msgIdOf(sharedDst);
        String dstType  = idx.instanceTypeName.get(idx.instanceNames.get(dstInstIdx));
        Map<Integer, Set<Integer>> sviForDst = svi.getOrDefault(dstType, Collections.emptyMap());

        // Find all msgIds that srcKeyJ sends to the SAME destination instance
        for (int tJ : targetsJ) {
            if (instanceOf(tJ) != dstInstIdx) continue;
            int dstMsgIdJ = msgIdOf(tJ);

            if (dstMsgIdI == dstMsgIdJ) {
                // Same msgsrv invoked by both — conflicts iff it writes anything
                Set<Integer> conflictsWithSelf = sviForDst.get(dstMsgIdI);
                if (conflictsWithSelf != null && !conflictsWithSelf.isEmpty()) return true;
                // Also treat same-msgsrv as write conflict if it writes any state var
                if (sviForDst.containsKey(dstMsgIdI)) return true;
            } else {
                Set<Integer> conflicts = sviForDst.get(dstMsgIdI);
                if (conflicts != null && conflicts.contains(dstMsgIdJ)) return true;
            }
        }
        return false;
    }

    /**
     * Computes the safety table: safe[instIdx][msgId] = true iff that msgsrv
     * is globally independent (no Shared Destination Interference with any other).
     */
    private static boolean[][] computeSafetyTable(
            SendGraph g,
            Map<Integer, Set<Integer>> causal,
            Map<String, Map<Integer, Set<Integer>>> svi,
            ModelIndex idx) {

        boolean[][] safe = new boolean[idx.instanceCount][idx.maxMsgId + 1];
        for (int i = 0; i < idx.instanceCount; i++)
            safe[i][0] = true; // msgId 0 = empty queue

        for (String instI : idx.instanceNames) {
            int iIdx = idx.instanceIndex.get(instI);
            ReactiveClassDeclaration rcdI = idx.typeToRcd.get(idx.instanceTypeName.get(instI));
            if (rcdI == null) continue;

            for (ReactiveClassDeclaration ancestor : inheritanceChain(rcdI, idx.typeToRcd)) {
                int base = idx.startMsgId.get(ancestor.getName());
                List<MsgsrvDeclaration> msgsrvs = ancestor.getMsgsrvs();
                for (int mi = 0; mi < msgsrvs.size(); mi++) {
                    int msgIdI  = base + mi;
                    int srcKeyI = key(iIdx, msgIdI);

                    if (g.unknown.contains(srcKeyI)) {
                        safe[iIdx][msgIdI] = false;
                        continue;
                    }

                    safe[iIdx][msgIdI] = !hasAnyInterference(srcKeyI, instI, g, causal, svi, idx);
                }
            }
        }
        return safe;
    }

    private static boolean hasAnyInterference(int srcKeyI, String instI,
            SendGraph g, Map<Integer, Set<Integer>> causal,
            Map<String, Map<Integer, Set<Integer>>> svi, ModelIndex idx) {

        for (String instJ : idx.instanceNames) {
            if (instJ.equals(instI)) continue;
            int jIdx = idx.instanceIndex.get(instJ);
            ReactiveClassDeclaration rcdJ = idx.typeToRcd.get(idx.instanceTypeName.get(instJ));
            if (rcdJ == null) continue;

            for (ReactiveClassDeclaration ancestor : inheritanceChain(rcdJ, idx.typeToRcd)) {
                int base = idx.startMsgId.get(ancestor.getName());
                List<MsgsrvDeclaration> msgsrvs = ancestor.getMsgsrvs();
                for (int mj = 0; mj < msgsrvs.size(); mj++) {
                    int srcKeyJ = key(jIdx, base + mj);
                    if (inSharedDestinationInterference(srcKeyI, srcKeyJ, g, causal, svi, idx))
                        return true;
                }
            }
        }
        return false;
    }

    // ── public entry point ────────────────────────────────────────────────────

    public static PORSafetyAnalyzer.Result analyze(RebecaModel rebecaModel) {
        ModelIndex idx    = new ModelIndex(rebecaModel);
        SendGraph  g      = buildSendGraph(idx);
        Map<Integer, Set<Integer>> causal = computeCausalTriggering(g);
        Map<String, Map<Integer, Set<Integer>>> svi = computeSharedVariableInterference(idx);
        boolean[][] safe  = computeSafetyTable(g, causal, svi, idx);

        List<List<Boolean>> table = new ArrayList<>();
        for (int i = 0; i < idx.instanceCount; i++) {
            List<Boolean> row = new ArrayList<>();
            for (int j = 0; j <= idx.maxMsgId; j++)
                row.add(safe[i][j]);
            table.add(row);
        }
        return new PORSafetyAnalyzer.Result(table, idx.maxMsgId);
    }

    // ── AST traversal helpers ─────────────────────────────────────────────────

    private static void collectSends(Statement stmt, List<DotPrimary> out) {
        if (stmt == null) return;
        if (stmt instanceof BlockStatement)
            for (Statement s : ((BlockStatement) stmt).getStatements()) collectSends(s, out);
        else if (stmt instanceof ConditionalStatement) {
            ConditionalStatement cs = (ConditionalStatement) stmt;
            collectSendsFromExpr(cs.getCondition(), out);
            collectSends(cs.getStatement(), out);
            if (cs.getElseStatement() != null) collectSends(cs.getElseStatement(), out);
        } else if (stmt instanceof WhileStatement) {
            collectSendsFromExpr(((WhileStatement) stmt).getCondition(), out);
            collectSends(((WhileStatement) stmt).getStatement(), out);
        } else if (stmt instanceof ForStatement)
            collectSends(((ForStatement) stmt).getStatement(), out);
        else if (stmt instanceof Expression)
            collectSendsFromExpr((Expression) stmt, out);
    }

    private static void collectSendsFromExpr(Expression expr, List<DotPrimary> out) {
        if (expr == null) return;
        if (expr instanceof DotPrimary) {
            DotPrimary dp = (DotPrimary) expr;
            if (dp.getLeft() != null && isReactiveClassType(dp.getLeft().getType())) {
                out.add(dp);
                collectSendsFromExpr(dp.getRight(), out);
            } else {
                collectSendsFromExpr(dp.getLeft(), out);
                collectSendsFromExpr(dp.getRight(), out);
            }
        } else if (expr instanceof BinaryExpression) {
            collectSendsFromExpr(((BinaryExpression) expr).getLeft(), out);
            collectSendsFromExpr(((BinaryExpression) expr).getRight(), out);
        } else if (expr instanceof UnaryExpression)
            collectSendsFromExpr(((UnaryExpression) expr).getExpression(), out);
        else if (expr instanceof TermPrimary && ((TermPrimary) expr).getParentSuffixPrimary() != null)
            for (Expression arg : ((TermPrimary) expr).getParentSuffixPrimary().getArguments())
                collectSendsFromExpr(arg, out);
    }

    private static void collectVarAccesses(Statement stmt, Set<String> stateVars,
            Set<String> writes, Set<String> reads) {
        if (stmt == null) return;
        if (stmt instanceof BlockStatement)
            for (Statement s : ((BlockStatement) stmt).getStatements())
                collectVarAccesses(s, stateVars, writes, reads);
        else if (stmt instanceof BinaryExpression && "=".equals(((BinaryExpression) stmt).getOperator())) {
            // assignments are BinaryExpression with "=" operator
            collectWrittenNames(((BinaryExpression) stmt).getLeft(), stateVars, writes);
            collectReadNames(((BinaryExpression) stmt).getRight(), stateVars, reads);
        } else if (stmt instanceof ConditionalStatement) {
            ConditionalStatement cs = (ConditionalStatement) stmt;
            collectReadNames(cs.getCondition(), stateVars, reads);
            collectVarAccesses(cs.getStatement(), stateVars, writes, reads);
            if (cs.getElseStatement() != null)
                collectVarAccesses(cs.getElseStatement(), stateVars, writes, reads);
        } else if (stmt instanceof WhileStatement) {
            collectReadNames(((WhileStatement) stmt).getCondition(), stateVars, reads);
            collectVarAccesses(((WhileStatement) stmt).getStatement(), stateVars, writes, reads);
        } else if (stmt instanceof ForStatement)
            collectVarAccesses(((ForStatement) stmt).getStatement(), stateVars, writes, reads);
        else if (stmt instanceof Expression)
            collectReadNames((Expression) stmt, stateVars, reads);
    }

    private static void collectWrittenNames(Expression expr, Set<String> stateVars, Set<String> writes) {
        if (expr instanceof TermPrimary) {
            String name = ((TermPrimary) expr).getName();
            if (stateVars.contains(name)) writes.add(name);
        }
    }

    private static void collectReadNames(Expression expr, Set<String> stateVars, Set<String> reads) {
        if (expr == null) return;
        if (expr instanceof TermPrimary) {
            TermPrimary tp = (TermPrimary) expr;
            if (stateVars.contains(tp.getName())) reads.add(tp.getName());
            if (tp.getParentSuffixPrimary() != null)
                for (Expression arg : tp.getParentSuffixPrimary().getArguments())
                    collectReadNames(arg, stateVars, reads);
        } else if (expr instanceof BinaryExpression) {
            collectReadNames(((BinaryExpression) expr).getLeft(), stateVars, reads);
            collectReadNames(((BinaryExpression) expr).getRight(), stateVars, reads);
        } else if (expr instanceof UnaryExpression)
            collectReadNames(((UnaryExpression) expr).getExpression(), stateVars, reads);
        else if (expr instanceof DotPrimary) {
            DotPrimary dp = (DotPrimary) expr;
            if (!isReactiveClassType(dp.getLeft() != null ? dp.getLeft().getType() : null))
                collectReadNames(dp.getLeft(), stateVars, reads);
        }
    }

    // ── model structure helpers ───────────────────────────────────────────────

    private static List<ReactiveClassDeclaration> inheritanceChain(
            ReactiveClassDeclaration rcd, Map<String, ReactiveClassDeclaration> typeToRcd) {
        List<ReactiveClassDeclaration> chain = new ArrayList<>();
        ReactiveClassDeclaration current = rcd;
        while (current != null) {
            chain.add(current);
            current = current.getExtends() != null
                    ? typeToRcd.get(current.getExtends().getTypeName()) : null;
        }
        return chain;
    }

    private static List<String> collectFullKnownRebecNames(ReactiveClassDeclaration rcd,
            Map<String, ReactiveClassDeclaration> typeToRcd) {
        List<ReactiveClassDeclaration> chain = inheritanceChain(rcd, typeToRcd);
        Collections.reverse(chain); // root first so slot indices match binding order
        List<String> names = new ArrayList<>();
        for (ReactiveClassDeclaration ancestor : chain)
            for (FieldDeclaration fd : ancestor.getKnownRebecs())
                for (VariableDeclarator vd : fd.getVariableDeclarators())
                    names.add(vd.getVariableName());
        return names;
    }

    private static Set<String> collectAllStateVarNames(ReactiveClassDeclaration rcd,
            Map<String, ReactiveClassDeclaration> typeToRcd) {
        Set<String> names = new HashSet<>();
        for (ReactiveClassDeclaration ancestor : inheritanceChain(rcd, typeToRcd))
            for (FieldDeclaration fd : ancestor.getStatevars())
                for (VariableDeclarator vd : fd.getVariableDeclarators())
                    names.add(vd.getVariableName());
        return names;
    }

    private static int computeMsgIdBase(ReactiveClassDeclaration rcd,
            Map<String, ReactiveClassDeclaration> typeToRcd) {
        int cnt = 1; // 0 reserved for empty queue
        ReactiveClassDeclaration current = rcd;
        while (current.getExtends() != null) {
            current = typeToRcd.get(current.getExtends().getTypeName());
            if (current == null) break;
            cnt += current.getMsgsrvs().size();
        }
        return cnt;
    }

    private static String resolveTargetInstance(Expression left, String senderInst,
            List<String> krNames, List<String> bindings) {
        if (!(left instanceof TermPrimary)) return null;
        String name = ((TermPrimary) left).getName();
        if ("self".equals(name)) return senderInst;
        if ("sender".equals(name)) return null;
        int slot = krNames.indexOf(name);
        if (slot >= 0 && bindings != null && slot < bindings.size()) return bindings.get(slot);
        return null;
    }

    private static Integer resolveMessageId(String msgName, String typeName, ModelIndex idx) {
        ReactiveClassDeclaration rcd = idx.typeToRcd.get(typeName);
        while (rcd != null) {
            int base = idx.startMsgId.get(rcd.getName());
            List<MsgsrvDeclaration> ms = rcd.getMsgsrvs();
            for (int i = 0; i < ms.size(); i++)
                if (msgName.equals(ms.get(i).getName())) return base + i;
            rcd = rcd.getExtends() != null ? idx.typeToRcd.get(rcd.getExtends().getTypeName()) : null;
        }
        return null;
    }

    private static boolean isReactiveClassType(Type t) {
        if (t == null) return false;
        Type base = (t instanceof ArrayType) ? ((ArrayType) t).getOrdinaryPrimitiveType() : t;
        return base.canTypeUpCastTo(CoreRebecaTypeSystem.REACTIVE_CLASS_TYPE);
    }
}
