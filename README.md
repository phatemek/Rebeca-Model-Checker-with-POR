# org.rebecalang.rmc

Rebeca Model Checker (RMC) with Partial Order Reduction (POR) for Timed Rebeca models.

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

### Example: train-queueoverflow

```bash
# Without POR
java -jar target/rmc-2.14.jar -s src/main/java/org/rebecalang/rmc/testrebecamodels/train-queueoverflow.txt \
  -e TIMED_REBECA -v 2.3 -x -o ./out/train-queueoverflow
g++ -std=c++11 -pthread -O2 ./out/train-queueoverflow/*.cpp -o execute
./execute -x statespace.xml

# With POR
java -jar target/rmc-2.14.jar -s src/main/java/org/rebecalang/rmc/testrebecamodels/train-queueoverflow.txt \
  -e TIMED_REBECA -v 2.3 -x -o ./out/train-queueoverflow-por --por
g++ -std=c++11 -pthread -O2 ./out/train-queueoverflow-por/*.cpp -o execute
./execute -x statespace.xml
```
