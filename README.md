# sml-test

[![CI](https://github.com/sjqtentacles/sml-test/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-test/actions/workflows/ci.yml)

A small, dependency-free test framework for the `sjqtentacles` Standard ML
libraries. It replaces the hand-rolled `Harness` that each library used to
carry: tests are first-class values grouped into named suites, assertions
raise a distinguished `TestFailure`, and `run` executes everything, prints
TAP-like output, and returns whether all tests passed. `runWith` hands the
same report to a function of yours instead of printing it, and `runTap14`
writes TAP version 14.

The output is plain text and **deterministic** -- byte-for-byte identical
across MLton and Poly/ML -- so runs under the two compilers can be diffed
directly.

The `Prop` substructure adds QuickCheck-style property testing on top of a
self-contained, splittable **SplitMix64** generator (no external RNG
dependency). A failing property shrinks its counterexample toward a minimal
failing case and prints the seed, so failures reproduce exactly.

## Layout

```
lib/github.com/sjqtentacles/sml-test/
  test.sig        signature TEST (incl. the Prop / Gen pieces)
  test.sml        implementation (Test :> TEST)
  sources.mlb     basis + sig/sml in dependency order
  sml-test.mlb    public basis re-export
test/             the framework's own test suite
```

The sole exported interface is the `Test` structure, ascribed opaquely
(`:>`) to `signature TEST`.

## Building / testing

```
make test        # build + run under MLton
make test-poly   # build + run under Poly/ML (via tools/polybuild)
make all-tests   # run under both, then compare their output byte for byte
make example     # build + run examples/demo.sml (example-poly for Poly/ML)
make clean
```

The suite in `test/test.sml` makes 481 checks.

## Usage

```sml
val suites =
  [ Test.suite "arithmetic"
      [ Test.test "addition" (fn () =>
          Test.assertEq (4, 2 + 2))
      , Test.test "near" (fn () =>
          Test.assertNear (1.0, 1.0 + 1.0e~9, 1.0e~6))
      , Test.test "throws" (fn () =>
          Test.assertRaises (fn () => raise Fail "boom"))
      ]

  (* A property: reversing a list twice is the identity. *)
  , Test.suite "properties"
      [ Test.propTest "rev . rev = id"
          (Test.Prop.forAll
             (Test.Prop.Gen.list (Test.Prop.Gen.intRange (0, 100)))
             (fn xs => List.rev (List.rev xs) = xs))
      ]
  ]

val ok = Test.run suites   (* prints the report; returns true iff all pass *)
```

Sample output:

```
# Suite: arithmetic
ok 1 - addition
ok 2 - near
ok 3 - throws
# Suite: properties
ok 4 - rev . rev = id

4 passed, 0 failed
```

When a property fails, the (shrunk) counterexample and seed are reported:

```
not ok 5 - bounded # property falsified: 50 (after 7 shrinks, seed 853C49E6748FEA9B)
```

Each result stays on one line: in names and failure reasons a line break is
printed as `\n` or `\r`, and `\` and `#` as `\\` and `\#`. A reason that starts
with `TODO` or `SKIP` gets the prefix `failed: `, so a TAP consumer does not
read it as a directive. `Test.resultLine` returns such a line without printing it.

This report is TAP-like, not TAP: it has no plan line, and the reason sits
where TAP puts a directive. For a consumer that wants real TAP, use
`runTap14` (below).

## Assertions

All of them raise `TestFailure` with the reason shown.

| Assertion | Fails with |
|---|---|
| `assert b` | `assertion failed` |
| `assertMsg msg b` | `msg` |
| `fail msg` (of any type) | `msg` |
| `assertEq (e, a)`, `assertNeq (e, a)` | `values differ`, `values unexpectedly equal` |
| `assertEqWith show (e, a)` | `expected <e>, got <a>` |
| `assertEqBy eq show (e, a)` | the same, for types without `=` |
| `assertEqInt (e, a)`, `assertEqBool (e, a)` | `expected 3, got ~4` |
| `assertEqString (e, a)` | `expected "abc", got "abd" (first difference at index 2)` |
| `assertEqList show (e, a)` | `lists differ at index 1: expected 2, got 5 (lengths 3 and 3)` |
| `assertBytes (e, a)` | `bytes differ at offset 2: expected 0A, got FF (lengths 3 and 3); expected 00010A, got 0001FF` |
| `assertNear (e, a, eps)` | `1 not within 0.25 of 1.5` |
| `assertNearRel (e, a, tol)` | `1000 not within relative 0.25 of 1500` |
| `assertRaises thunk` | `expected an exception` |
| `assertRaisesWith accepts thunk` | that, or `unexpected exception: Fail: typo` |
| `assertSome opt` (returns the value) | `expected SOME, got NONE` |
| `assertNone show opt` | `expected NONE, got SOME ~3` |

`assertNear` passes when `|e - a| <= eps`, `assertNearRel` when
`|e - a| <= tol * max (|e|, |a|)`. Neither accepts a NaN or an infinity, not
even `(inf, inf)`; compare those with `assertEqBy Real.==`.

`exnText : exn -> string` is the rendering used for unexpected exceptions:
`Fail: <message>`, `TestFailure: <reason>`, `Io: <file name>`,
`SysErr: <message>`, and the bare name for anything else. It exists because
`General.exnMessage` prints differently under each compiler.

## Running

```sml
val run      : suite list -> bool
val runWith  : { emit : string -> unit, filter : string -> bool, failFast : bool }
               -> suite list -> summary
val runTap14 : (the same arguments and result as runWith)

type summary =
  { passed : int, failed : int, skipped : int
  , failures : { suite : string, name : string, reason : string } list }
```

`runWith` produces the report `run` prints, piece by piece through `emit`,
and returns the counts and the failed tests. Three things differ from `run`:

- `filter` is asked about `suiteName ^ "/" ^ testName`; tests it rejects are
  not run, numbered or counted.
- With `failFast`, nothing runs after the first failure.
- An unexpected exception is shown with `exnText`
  (`unexpected exception: Fail: kaboom`). `run` keeps printing the name only
  (`unexpected exception: Fail`), so that existing transcripts do not change.

`runTap14` writes TAP version 14 instead: the version line, the plan, one
test point per test named `suite: name`, the failure reason in a YAML block,
and the totals as comments. With `failFast` a failure is followed by
`Bail out!`.

Tests can be marked before they are put in a suite:

```sml
Test.skip "needs a network" (Test.test "fetch" ...)   (* not run *)
Test.todo "hex input"       (Test.test "hex" ...)     (* run, expected to fail *)
Test.only                   (Test.test "this one" ...)
```

A skipped test is reported as `ok N - name # SKIP reason`. A `todo` test that
fails is reported as `not ok N - name # TODO reason` and does not fail the
run; one that passes is reported as `ok N - name # TODO reason`. When any
test of a run is marked `only`, the unmarked ones are skipped. Skipped tests
and failing `todo` tests are counted in `summary.skipped`, and the last line
of the plain report then reads `2 passed, 0 failed, 2 skipped`.

## Property testing (`Prop`)

`Prop.forAll gen pred` builds a `property`; `Prop.check seed prop` runs it
over `Prop.numTests` (100) cases from a given seed and returns a `result`
(`Passed n` or `Failed { counterexample, seed, shrinks }`). `propTest` wraps
a property as a `test` using the fixed `Prop.defaultSeed` for reproducibility.

| | |
|---|---|
| `forAll gen pred` | the property; a predicate that raises counts as false |
| `forAllShow gen show pred` | prints the counterexample with `show` |
| `forAllUnit gen body` | `body` uses the assertions; it fails by raising |
| `check seed prop` | 100 cases, shrinking without limit |
| `checkWith {seed, numTests, maxShrinks} prop` | returns `{result, testsRun}` |
| `propTest name prop` | a test: `check` from `defaultSeed` |
| `propTestWith {seed, numTests, maxShrinks} name prop` | a test: `checkWith` |

`forAllShow` and `forAllUnit` add the reason to the counterexample --
`[1,0] (values differ)`, `0 (raised Div)` -- and report an exception raised
while generating as the counterexample `<exception Div while generating>`.
`forAll` is unchanged: no reason, and such an exception escapes from `check`.

A `propTestWith` failure also says which case failed:
`property falsified: 50 (after 1 tests, 7 shrinks, seed 853C49E6748FEA9B)`.
The seed printed is the seed of the run (in hex, without `0wx`); the failing
case is case number `testsRun` from that seed.

### Generators (`Prop.Gen`)

Every generator samples a value from a seed, proposes simpler values for a
failing one, and prints it.

| Generator | Draws | Shrinks toward | Prints as |
|---|---|---|---|
| `int` | -1000..1000 | 0 | `~12` |
| `intRange (lo, hi)` | uniform in `[lo, hi]` | 0, inside the range | `~12` |
| `intInfRange (lo, hi)` | the same for `IntInf.int`, any width | 0, inside the range | `~12` |
| `real` | `[0, 1)` | nothing | `0.25` |
| `realRange (lo, hi)` | `[lo, hi]` | 0, then the whole part, inside the range | `0.25` |
| `bool` | | `false` | `true` |
| `char` | printable ASCII | `a`, from above it only | `#"x"` |
| `charRange (lo, hi)` | uniform in `[lo, hi]` | `a`, `A`, `0`, space, then `lo` | `#"x"` |
| `string` | 0..7 of `char` | shorter, then simpler characters | `"ab"` |
| `stringOfRange (lo, hi)` | `lo..hi` of `char` | the same, not below `lo` | `"ab"` |
| `stringOf charGen` | 0..7 of `charGen` | the same | `"ab"` |
| `word8` | any byte | `0w0` | `0wxFF` |
| `word64` | any word | `0w0` | `0wx3E8` |
| `bytes (lo, hi)` | `Word8Vector`, length `lo..hi` | shorter, then smaller bytes | `000AFF` |
| `list g` | 0..5 of `g` | shorter, then smaller elements | `[1,2]` |
| `listOfRange (lo, hi) g` | `lo..hi` of `g` | the same, not below `lo` | `[1,2]` |
| `listOfLength n g`, `nonEmptyList g` | `n`, and 1..5, of `g` | the same | `[1,2]` |
| `vector g` | as `list g` | as `list g` | `#[1,2]` |
| `option g` | `NONE` one time in four | `NONE`, then a smaller `SOME` | `SOME 3` |
| `tuple2 (a, b)`, `tuple3 (a, b, c)` | independent components | one component at a time | `(1,"a")` |
| `union gs` | as `oneof gs` | every sub-generator's candidates | with the first one's printer |
| `frequency [(w, g), ...]` | `g` with probability `w / total` | as `union` | as `union` |
| `elements show xs` | as `choose xs` | the head of `xs` | with `show` |
| `oneof gs`, `choose xs` | one sub-generator, one element | nothing | `<oneof>`, `<choose>` |
| `map f g`, `bind g k`, `pure x` | | nothing | `<mapped>`, `<bound>`, `<?>` |

The last two rows cannot print or shrink what they draw, because nothing
tells them how. Three functions supply what is missing:

```sml
Gen.withShow   : ('a -> string) -> 'a gen -> 'a gen
Gen.withShrink : ('a -> 'a list) -> 'a gen -> 'a gen
Gen.imap       : ('a -> 'b) * ('b -> 'a) -> 'a gen -> 'b gen
```

`imap (f, inverse)` is `map f` that keeps the shrinker and the printer by
going back through `inverse`; a value is printed as its pre-image unless
`withShow` says otherwise. For a generator of your own type:

```sml
datatype colour = Red | Green | Blue
fun name Red = "Red" | name Green = "Green" | name Blue = "Blue"
val colour = Gen.elements name [Red, Green, Blue]
```

Note what `imap` prints: `imap (fn n => 2 * n, fn m => m div 2) (intRange (0, 100))`
with the property `n < 50` reports `25`, the pre-image of the failing value
50. Add `withShow Int.toString` to see `50`.

`Gen.sample g seed`, `Gen.shrink g x` and `Gen.show g x` give access to the
three parts of a generator.

Reals print in the shortest fixed-point form that reads back exactly (`0.25`,
`50`), and otherwise in scientific notation: a typical draw of `real` prints
as `9.7048117905769249E~1`.

**Long lists.** `listOfRange`, `stringOfRange` and `bytes` accept any length.
A failing list of more than 8 elements is first tried without whole runs of
elements, so its length comes down quickly, but each shrink step still builds
and tries about n candidates of n elements, and there can be n steps: a
fraction of a second for 150 elements, about a minute for 1,000. `check` and
`propTest` shrink without limit; for long ranges use `checkWith` or
`propTestWith` with a `maxShrinks`.

`union` and `frequency` shrink a value inside the sub-range it came from (or
into an earlier one), not across disjoint ranges: over `intRange (10, 20)` and
`intRange (100, 200)`, the property `n < 12` is reported as `100`.

A generator raises `Domain` when it is built from an empty range or list:
`intRange (1, 0)`, `oneof []`, `choose []`, `listOfRange (3, 2)`,
`frequency` with no positive weight, `realRange` with a bound that is not
finite. Sized generators, `suchThat`, function generators and integrated
(rose-tree) shrinking live in `sml-check`, which builds on this library.

## Example

`make example` builds and runs [`examples/demo.sml`](examples/demo.sml), which
runs a direct `Prop.check`, then a suite of assertion tests and a property
test through `run`, then a failing property, a run captured with `runWith`,
and the same suite as TAP 14 (output is byte-identical under MLton and
Poly/ML):

```
=== sml-test demo ===

-- direct property check (Prop.check) --
passed 100 cases

-- suite run (assertions + a property test) --
# Suite: arithmetic
ok 1 - addition
ok 2 - assertMsg
ok 3 - assertNeq
ok 4 - assertRaises
ok 5 - assertNear
# Suite: properties
ok 6 - reverse twice is identity
ok 7 - append length adds

7 passed, 0 failed

all passed? true

-- a failing property, with the reason (Prop.forAllUnit) --
case 2 failed: [1,0] (not sorted) (11 shrinks)

-- a captured run (runWith), then the same suite as TAP 14 --
# Suite: parsing
ok 1 - digits
not ok 2 - greeting # expected "hello", got "hallo" (first difference at index 1)
not ok 3 - bytes # bytes differ at offset 1: expected 02, got 03 (lengths 2 and 2); expected 0102, got 0103
ok 4 - fetch # SKIP needs a network
not ok 5 - hex # TODO hex input
ok 6 - round trip

2 passed, 2 failed, 2 skipped
failed: parsing/greeting
failed: parsing/bytes

TAP version 14
1..6
ok 1 - parsing: digits
not ok 2 - parsing: greeting
  ---
  message: "expected \"hello\", got \"hallo\" (first difference at index 1)"
  suite: "parsing"
  ...
not ok 3 - parsing: bytes
  ---
  message: "bytes differ at offset 1: expected 02, got 03 (lengths 2 and 2); expected 0102, got 0103"
  suite: "parsing"
  ...
ok 4 - parsing: fetch # SKIP needs a network
not ok 5 - parsing: hex # TODO hex input
  ---
  message: "expected 255, got 0"
  suite: "parsing"
  ...
ok 6 - parsing: round trip
# passed: 2
# failed: 2
# skipped: 2
```

## License

MIT. See [LICENSE](LICENSE).
