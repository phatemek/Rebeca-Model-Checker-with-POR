# org.rebecalang.rmc

Rebeca Model Checker (RMC) with Partial Order Reduction (POR) and Symmetry Reduction for Timed Rebeca models.

## Build

```bash
mvn package -P executable -DskipTests
```

This produces `target/rmc-2.14.jar`.

## Running a model

### Step 1 — Generate C++ from a Rebeca model

```bash
java -jar target/rmc-2.14.jar \
  -s <model.rebeca> \
  -e TIMED_REBECA \
  -v 2.3 \
  -x \
  -o <output_dir>
```

To enable **Partial Order Reduction**, add `--por`:

```bash
java -jar target/rmc-2.14.jar \
  -s <model.rebeca> \
  -e TIMED_REBECA \
  -v 2.3 \
  -x \
  -o <output_dir> \
  --por
```

To enable **Symmetry Reduction**, add `--symm`:

```bash
java -jar target/rmc-2.14.jar \
  -s <model.rebeca> \
  -e TIMED_REBECA \
  -v 2.3 \
  -x \
  -o <output_dir> \
  --symm
```

To enable **both POR and Symmetry Reduction** together:

```bash
java -jar target/rmc-2.14.jar \
  -s <model.rebeca> \
  -e TIMED_REBECA \
  -v 2.3 \
  -x \
  -o <output_dir> \
  --por --symm
```

### Step 2 — Compile the generated C++

```bash
g++ -std=c++11 -pthread -O2 <output_dir>/*.cpp -o execute
```

### Step 3 — Run the model checker

```bash
./execute -x statespace.xml
```

## Test models

Test models are located in `src/main/java/org/rebecalang/rmc/testrebecamodels/`.
