(* Tests for sml-test, the test framework itself.

   We exercise the framework using the legacy `Harness` (so the meta-tests do
   not depend on the thing under test). Assertions are checked by confirming a
   passing assertion is silent and a failing one raises `Test.TestFailure`;
   `run` is checked by invoking it on small in-memory suites and inspecting the
   returned boolean; `runWith` and `runTap14` hand their report to the test,
   which compares it whole. Generators are checked over 1,000 fixed seeds,
   and `check` against a model of it written from Gen.sample, Gen.shrink and
   Gen.show alone. *)

structure TestTests =
struct
  open Harness
  structure P = Test.Prop

  fun isPass (P.Passed _) = true
    | isPass _ = false
  fun isFail (P.Failed _) = true
    | isFail _ = false

  fun ceOf (P.Failed { counterexample, ... }) = counterexample
    | ceOf (P.Passed _) = "<passed>"

  (* Every real constant the tests below use, named once. Real literals
     written inside small functions have crashed the code generator of
     Poly/ML 5.7.1 (the CI compiler) in other libraries. *)
  structure R =
  struct
    val n0 : real = ~0.0
    val n1 : real = ~1.0
    val n1000 : real = ~1000.0
    val n1001 : real = ~1001.0
    val n1_5 : real = ~1.5
    val n1e300 : real = ~1.0E300
    val n1e6 : real = ~1.0E6
    val n2 : real = ~2.0
    val n50 : real = ~50.0
    val n7_5 : real = ~7.5
    val r0 : real = 0.0
    val r0_01 : real = 0.01
    val r0_1 : real = 0.1
    val r0_125 : real = 0.125
    val r0_25 : real = 0.25
    val r0_5 : real = 0.5
    val r1 : real = 1.0
    val r10 : real = 10.0
    val r100 : real = 100.0
    val r1000 : real = 1000.0
    val r1001 : real = 1001.0
    val r1500 : real = 1500.0
    val r1_001e300 : real = 1.001E300
    val r1_5 : real = 1.5
    val r1e300 : real = 1.0E300
    val r1e6 : real = 1.0E6
    val r1e9 : real = 1.0E9
    val r2 : real = 2.0
    val r2_5 : real = 2.5
    val r3 : real = 3.0
    val r3_5 : real = 3.5
    val r5 : real = 5.0
    val r50 : real = 50.0
    val r7_5 : real = 7.5
  end

  (* ---- Helpers for the tests below ------------------------------------ *)

  structure G = Test.Prop.Gen
  structure W = Word64

  fun isDomain Domain = true
    | isDomain _ = false

  (* The reason a thunk fails with, as the report would show it. *)
  fun reasonOf thunk =
    (ignore (thunk ()); "<no failure>")
    handle Test.TestFailure msg => msg
         | e => "<exception " ^ exnName e ^ ">"

  fun silent thunk = (ignore (thunk ()); true) handle _ => false
  fun raisesDomain thunk = (ignore (thunk ()); false) handle e => isDomain e

  (* 1,000 fixed seeds: each is the SplitMix64 output of the one before. *)
  val thousand : W.word list =
    let
      fun go (0, _, acc) = List.rev acc
        | go (k, s, acc) = go (k - 1, G.sample G.word64 s, s :: acc)
    in go (1000, 0wx1234, []) end

  fun draws g = List.map (G.sample g) thousand
  fun count pred xs = List.length (List.filter pred xs)
  fun hits eq xs x = List.exists (fn y => eq (x, y)) xs

  (* Both generators draw the same value from each of the 1,000 seeds. *)
  fun sameDraws eq (g1, g2) =
    ListPair.allEq eq (draws g1, draws g2)

  fun showResult r =
    case r of
        P.Passed n => "Passed " ^ Int.toString n
      | P.Failed { counterexample, seed, shrinks } =>
          "Failed " ^ counterexample ^ " after " ^ Int.toString shrinks
          ^ " shrinks, seed " ^ W.toString seed

  (* The counterexample `check` reports from the default seed. *)
  fun ceFor gen pred = ceOf (P.check P.defaultSeed (P.forAll gen pred))

  (* An independent model of `checkWith`, built only from Gen.sample,
     Gen.shrink and Gen.show: case i is sampled from seed + i * gamma (the
     SplitMix64 increment), and a failing value is replaced by its first
     failing shrink candidate until none fails or the budget is spent.
     Returns (counterexample, shrinks, index of the failing case). *)
  val gamma : W.word = 0wx9E3779B97F4A7C15
  fun model { seed, numTests, maxShrinks } g pred =
    let
      fun minimise (v, steps) =
        if steps >= maxShrinks then (v, steps)
        else
          case List.find (fn c => not (pred c)) (G.shrink g v) of
              NONE => (v, steps)
            | SOME c => minimise (c, steps + 1)
      fun loop (i, s) =
        if i > numTests then NONE
        else
          let val s' = W.+ (s, gamma)
              val x = G.sample g s'
          in
            if pred x then loop (i + 1, s')
            else
              let val (v, steps) = minimise (x, 0)
              in SOME (G.show g v, steps, i) end
          end
    in loop (1, seed) end

  fun agreesWithModel config g pred =
    let val { result, testsRun } = P.checkWith config (P.forAll g pred)
    in
      case (result, model config g pred) of
          (P.Passed n, NONE) =>
            n = #numTests config andalso testsRun = #numTests config
        | (P.Failed { counterexample, seed, shrinks }, SOME (ce, steps, i)) =>
            counterexample = ce andalso shrinks = steps andalso testsRun = i
            andalso seed = #seed config
        | _ => false
    end

  val unlimited = 1000000
  fun config seed = { seed = seed, numTests = 100, maxShrinks = unlimited }

  (* A run with its report collected instead of printed. *)
  fun capture runner { filter, failFast } suites =
    let
      val pieces = ref []
      val summary =
        runner { emit = fn piece => pieces := piece :: !pieces
               , filter = filter, failFast = failFast } suites
    in (String.concat (List.rev (!pieces)), summary) end

  val everything = { filter = fn (_ : string) => true, failFast = false }

  fun showSummary ({ passed, failed, skipped, failures } : Test.summary) =
    Int.toString passed ^ "/" ^ Int.toString failed ^ "/"
    ^ Int.toString skipped ^ " "
    ^ String.concatWith "; "
        (List.map (fn { suite, name, reason } =>
                     suite ^ "/" ^ name ^ ": " ^ reason) failures)

  exception Custom
  exception Carrying of int

  (* ---- Assertions that show their values -------------------------------- *)

  fun runAssertions () =
    let
      val () = section "fail"
      val () = checkString "fail raises TestFailure with its reason"
                 ("boom", reasonOf (fn () => Test.fail "boom"))
      val () = checkString "fail with an empty reason"
                 ("", reasonOf (fn () => Test.fail ""))
      val () = checkInt "fail has any result type"
                 (1, (if true then 1 else Test.fail "unreached"))

      val () = section "existing assertions raise TestFailure"
      val () = checkString "assert false"
                 ("assertion failed", reasonOf (fn () => Test.assert false))
      val () = checkString "assertMsg false"
                 ("boom", reasonOf (fn () => Test.assertMsg "boom" false))
      val () = checkString "assertEq differing"
                 ("values differ", reasonOf (fn () => Test.assertEq (3, 4)))
      val () = checkString "assertNeq equal"
                 ("values unexpectedly equal",
                  reasonOf (fn () => Test.assertNeq (3, 3)))
      val () = checkString "assertRaises without an exception"
                 ("expected an exception",
                  reasonOf (fn () => Test.assertRaises (fn () => 1)))
      val () = checkString "assertNear outside epsilon"
                 ("1 not within 0.25 of 1.5",
                  reasonOf (fn () => Test.assertNear (R.r1, R.r1_5, R.r0_25)))

      val () = section "assertNear: NaN and infinities"
      val inf = Real.posInf
      val nan = inf - inf
      val () = checkString "NaN expected"
                 ("nan not within 1 of 0",
                  reasonOf (fn () => Test.assertNear (nan, R.r0, R.r1)))
      val () = checkString "NaN actual"
                 ("0 not within 1 of nan",
                  reasonOf (fn () => Test.assertNear (R.r0, nan, R.r1)))
      val () = checkString "NaN is not near NaN"
                 ("nan not within 1 of nan",
                  reasonOf (fn () => Test.assertNear (nan, nan, R.r1)))
      val () = checkString "NaN epsilon"
                 ("1 not within nan of 1",
                  reasonOf (fn () => Test.assertNear (R.r1, R.r1, nan)))
      val () = checkString "inf is not near inf"
                 ("inf not within 1 of inf",
                  reasonOf (fn () => Test.assertNear (inf, inf, R.r1)))
      val () = checkString "inf is not near ~inf"
                 ("inf not within 1 of ~inf",
                  reasonOf (fn () => Test.assertNear (inf, ~inf, R.r1)))
      val () = checkString "finite is not near inf, even with inf epsilon"
                 ("1 not within inf of inf",
                  reasonOf (fn () => Test.assertNear (R.r1, inf, inf)))
      val () = check "infinite epsilon accepts any finite pair"
                 (silent (fn () => Test.assertNear (R.n1e300, R.r1e300, inf)))
      val () = check "zero epsilon accepts equal values"
                 (silent (fn () => Test.assertNear (R.r2_5, R.r2_5, R.r0)))
      val () = check "negative zero is near zero"
                 (silent (fn () => Test.assertNear (R.r0, R.n0, R.r0)))
      val () = checkString "negative epsilon accepts nothing"
                 ("1 not within ~1 of 1",
                  reasonOf (fn () => Test.assertNear (R.r1, R.r1, R.n1)))
      val () = check "infinities compare equal with assertEqBy Real.=="
                 (silent (fn () =>
                    Test.assertEqBy Real.== Real.toString (inf, inf)))

      val () = section "assertNearRel"
      val () = check "within the relative tolerance"
                 (silent (fn () => Test.assertNearRel (R.r1000, R.r1001, R.r0_01)))
      val () = check "scales with the magnitude"
                 (silent (fn () =>
                    Test.assertNearRel (R.r1e300, R.r1_001e300, R.r0_01)))
      val () = checkString "outside the relative tolerance"
                 ("1000 not within relative 0.25 of 1500",
                  reasonOf (fn () =>
                    Test.assertNearRel (R.r1000, R.r1500, R.r0_25)))
      val () = check "the boundary is inside"
                 (silent (fn () => Test.assertNearRel (R.r1, R.r2, R.r0_5)))
      val () = check "equal values with zero tolerance"
                 (silent (fn () => Test.assertNearRel (R.r3_5, R.r3_5, R.r0)))
      val () = check "zero equals zero"
                 (silent (fn () => Test.assertNearRel (R.r0, R.r0, R.r0)))
      val () = checkString "nothing but zero is relatively near zero"
                 ("0 not within relative 0.5 of 0.125",
                  reasonOf (fn () => Test.assertNearRel (R.r0, R.r0_125, R.r0_5)))
      val () = check "the sign of the values does not matter"
                 (silent (fn () => Test.assertNearRel (R.n1000, R.n1001, R.r0_01)))
      val () = checkString "opposite signs are far apart"
                 ("1 not within relative 0.5 of ~1",
                  reasonOf (fn () => Test.assertNearRel (R.r1, R.n1, R.r0_5)))
      val () = checkString "NaN is never near"
                 ("nan not within relative 1 of nan",
                  reasonOf (fn () => Test.assertNearRel (nan, nan, R.r1)))
      val () = checkString "inf is never near"
                 ("inf not within relative 1 of inf",
                  reasonOf (fn () => Test.assertNearRel (inf, inf, R.r1)))
      val () = checkString "negative tolerance accepts nothing"
                 ("1 not within relative ~1 of 1",
                  reasonOf (fn () => Test.assertNearRel (R.r1, R.r1, R.n1)))

      val () = section "assertEqWith / assertEqBy / assertEqInt / assertEqBool"
      val () = check "assertEqWith equal is silent"
                 (silent (fn () => Test.assertEqWith Int.toString (3, 3)))
      val () = checkString "assertEqWith shows both values"
                 ("expected <3>, got <4>",
                  reasonOf (fn () =>
                    Test.assertEqWith (fn n => "<" ^ Int.toString n ^ ">")
                      (3, 4)))
      val () = check "assertEqInt equal is silent"
                 (silent (fn () => Test.assertEqInt (~7, ~7)))
      val () = checkString "assertEqInt shows both ints"
                 ("expected 3, got ~4",
                  reasonOf (fn () => Test.assertEqInt (3, ~4)))
      val () = check "assertEqBool equal is silent"
                 (silent (fn () => Test.assertEqBool (false, false)))
      val () = checkString "assertEqBool shows both"
                 ("expected true, got false",
                  reasonOf (fn () => Test.assertEqBool (true, false)))
      fun sameParity (a, b) = a mod 2 = b mod 2
      val () = check "assertEqBy uses the given equality"
                 (silent (fn () =>
                    Test.assertEqBy sameParity Int.toString (2, 40)))
      val () = checkString "assertEqBy shows both values"
                 ("expected 2, got 41",
                  reasonOf (fn () =>
                    Test.assertEqBy sameParity Int.toString (2, 41)))
      val () = check "assertEqBy works on a type without equality"
                 (silent (fn () =>
                    Test.assertEqBy Real.== (fn _ => "?") (R.r0_5, R.r0_5)))

      val () = section "assertEqString"
      val () = check "equal strings are silent"
                 (silent (fn () => Test.assertEqString ("abc", "abc")))
      val () = check "empty strings are equal"
                 (silent (fn () => Test.assertEqString ("", "")))
      val () = checkString "names the first differing index"
                 ("expected \"abc\", got \"abd\" (first difference at index 2)",
                  reasonOf (fn () => Test.assertEqString ("abc", "abd")))
      val () = checkString "difference at index 0"
                 ("expected \"x\", got \"y\" (first difference at index 0)",
                  reasonOf (fn () => Test.assertEqString ("x", "y")))
      val () = checkString "a prefix differs at its length"
                 ("expected \"ab\", got \"abc\" (first difference at index 2)",
                  reasonOf (fn () => Test.assertEqString ("ab", "abc")))
      val () = checkString "empty against non-empty"
                 ("expected \"\", got \"a\" (first difference at index 0)",
                  reasonOf (fn () => Test.assertEqString ("", "a")))
      val () = checkString "quotes, backslashes and line breaks are escaped"
                 ("expected \"a\\\"b\\\\\", got \"a\\nb\\t\" "
                  ^ "(first difference at index 1)",
                  reasonOf (fn () => Test.assertEqString ("a\"b\\", "a\nb\t")))
      val () = checkString "control and high characters are escaped"
                 ("expected \"\\^@\\^A\\^_\", got \"\\127\\128\\255\" "
                  ^ "(first difference at index 0)",
                  reasonOf (fn () =>
                    Test.assertEqString ("\000\001\031", "\127\128\255")))
      val () = checkString "the named escapes"
                 ("expected \"\\a\\b\\t\\n\\v\\f\\r\", got \"\" "
                  ^ "(first difference at index 0)",
                  reasonOf (fn () =>
                    Test.assertEqString ("\a\b\t\n\v\f\r", "")))

      val () = section "assertEqList"
      val ints = Test.assertEqList Int.toString
      val () = check "equal lists are silent"
                 (silent (fn () => ints ([1, 2, 3], [1, 2, 3])))
      val () = check "empty lists are equal"
                 (silent (fn () => ints ([], [])))
      val () = checkString "names the first differing index"
                 ("lists differ at index 1: expected 2, got 5 (lengths 3 and 3)",
                  reasonOf (fn () => ints ([1, 2, 3], [1, 5, 4])))
      val () = checkString "actual is longer"
                 ("lists differ at index 2: expected end of list, got 3 "
                  ^ "(lengths 2 and 3)",
                  reasonOf (fn () => ints ([1, 2], [1, 2, 3])))
      val () = checkString "actual is shorter"
                 ("lists differ at index 1: expected 2, got end of list "
                  ^ "(lengths 2 and 1)",
                  reasonOf (fn () => ints ([1, 2], [1])))
      val () = checkString "empty against non-empty"
                 ("lists differ at index 0: expected end of list, got 9 "
                  ^ "(lengths 0 and 1)",
                  reasonOf (fn () => ints ([], [9])))

      val () = section "assertBytes"
      val bv = Word8Vector.fromList
      val () = check "equal vectors are silent"
                 (silent (fn () =>
                    Test.assertBytes (bv [0w0, 0w255], bv [0w0, 0w255])))
      val () = check "empty vectors are equal"
                 (silent (fn () => Test.assertBytes (bv [], bv [])))
      val () = checkString "names the first differing offset"
                 ("bytes differ at offset 2: expected 0A, got FF "
                  ^ "(lengths 3 and 3); expected 00010A, got 0001FF",
                  reasonOf (fn () =>
                    Test.assertBytes (bv [0w0, 0w1, 0w10], bv [0w0, 0w1, 0w255])))
      val () = checkString "actual is longer"
                 ("bytes differ at offset 1: expected end of input, got 7F "
                  ^ "(lengths 1 and 2); expected 80, got 807F",
                  reasonOf (fn () =>
                    Test.assertBytes (bv [0w128], bv [0w128, 0w127])))
      val () = checkString "actual is empty"
                 ("bytes differ at offset 0: expected 01, got end of input "
                  ^ "(lengths 1 and 0); expected 01, got <empty>",
                  reasonOf (fn () => Test.assertBytes (bv [0w1], bv [])))
      val () = check "all 256 byte values compare equal to themselves"
                 (silent (fn () =>
                    let val all = Word8Vector.tabulate (256, Word8.fromInt)
                    in Test.assertBytes (all, all) end))

      val () = section "assertRaisesWith"
      val () = check "an accepted exception is silent"
                 (silent (fn () =>
                    Test.assertRaisesWith (fn Div => true | _ => false)
                      (fn () => 1 div 0)))
      val () = checkString "no exception"
                 ("expected an exception",
                  reasonOf (fn () =>
                    Test.assertRaisesWith (fn _ => true) (fn () => 1)))
      val () = checkString "the wrong exception is named"
                 ("unexpected exception: Div",
                  reasonOf (fn () =>
                    Test.assertRaisesWith (fn Overflow => true | _ => false)
                      (fn () => 1 div 0)))
      val () = checkString "the wrong exception's message is shown"
                 ("unexpected exception: Fail: typo",
                  reasonOf (fn () =>
                    Test.assertRaisesWith isDomain
                      (fn () => raise Fail "typo")))
      val () = check "the predicate can inspect the exception"
                 (silent (fn () =>
                    Test.assertRaisesWith
                      (fn Carrying n => n = 7 | _ => false)
                      (fn () => raise Carrying 7)))
      val () = checkString "a rejected carried value"
                 ("unexpected exception: Carrying",
                  reasonOf (fn () =>
                    Test.assertRaisesWith
                      (fn Carrying n => n = 7 | _ => false)
                      (fn () => raise Carrying 8)))
      val () = check "a TestFailure from the thunk can be accepted"
                 (silent (fn () =>
                    Test.assertRaisesWith
                      (fn Test.TestFailure m => m = "inner" | _ => false)
                      (fn () => Test.fail "inner")))

      val () = section "assertSome / assertNone"
      val () = checkInt "assertSome returns the value"
                 (5, Test.assertSome (SOME 5))
      val () = checkString "assertSome on NONE"
                 ("expected SOME, got NONE",
                  reasonOf (fn () => Test.assertSome (NONE : int option)))
      val () = check "assertNone on NONE is silent"
                 (silent (fn () => Test.assertNone Int.toString NONE))
      val () = checkString "assertNone on SOME shows the value"
                 ("expected NONE, got SOME ~3",
                  reasonOf (fn () => Test.assertNone Int.toString (SOME ~3)))

      val () = section "exnText"
      val () = checkString "Fail carries its message"
                 ("Fail: kaboom", Test.exnText (Fail "kaboom"))
      val () = checkString "Fail with an empty message"
                 ("Fail: ", Test.exnText (Fail ""))
      val () = checkString "TestFailure carries its reason"
                 ("TestFailure: values differ",
                  Test.exnText (Test.TestFailure "values differ"))
      val () = checkString "Io shows the file name"
                 ("Io: data.txt",
                  Test.exnText (IO.Io { name = "data.txt", function = "openIn"
                                      , cause = Div }))
      val () = checkString "SysErr shows its message"
                 ("SysErr: no such thing",
                  Test.exnText (OS.SysErr ("no such thing", NONE)))
      val () = checkString "a Basis exception is named"
                 ("Div", Test.exnText Div)
      val () = checkString "Subscript" ("Subscript", Test.exnText Subscript)
      val () = checkString "a user exception is named"
                 ("Custom", Test.exnText Custom)
      val () = checkString "a carried value is not shown"
                 ("Carrying", Test.exnText (Carrying 3))
    in
      ()
    end

  (* ---- The generators that were there from the start --------------------- *)

  fun runGenerators () =
    let
      val () = section "Gen: SplitMix64 reference vectors"
      (* The first two outputs of SplitMix64 from seed 0, as published with
         the reference implementation. Gen.word64 returns the output for a
         seed; the next state is the seed plus the increment. *)
      val () = checkString "first output from seed 0"
                 ("E220A8397B1DCDAF", W.toString (G.sample G.word64 0w0))
      val () = checkString "second output from seed 0"
                 ("6E789E6AA1B965F4", W.toString (G.sample G.word64 gamma))
      val () = checkInt "the 1,000 test seeds are distinct"
                 (1000,
                  List.length
                    (List.foldl
                       (fn (s, seen) =>
                          if List.exists (fn t => t = s) seen then seen
                          else s :: seen)
                       [] thousand))

      val () = section "Gen: ranges over 1,000 fixed seeds"
      val ints = draws G.int
      val () = check "int stays in [~1000, 1000]"
                 (List.all (fn n => n >= ~1000 andalso n <= 1000) ints)
      val () = check "int draws both signs"
                 (List.exists (fn n => n < 0) ints
                  andalso List.exists (fn n => n > 0) ints)
      val small = draws (G.intRange (~2, 2))
      val () = check "intRange stays in range"
                 (List.all (fn n => n >= ~2 andalso n <= 2) small)
      val () = check "intRange draws every value, both endpoints included"
                 (List.all (hits (op =) small) [~2, ~1, 0, 1, 2])
      val () = check "intRange (n, n) is constant"
                 (List.all (fn n => n = 7) (draws (G.intRange (7, 7))))
      val reals = draws G.real
      val () = check "real stays in [0, 1)"
                 (List.all (fn r => r >= R.r0 andalso r < R.r1) reals)
      val () = check "real draws both halves"
                 (List.exists (fn r => r < R.r0_5) reals
                  andalso List.exists (fn r => r >= R.r0_5) reals)
      val bools = draws G.bool
      val () = check "bool draws both values"
                 (List.exists (fn b => b) bools
                  andalso List.exists not bools)
      val chars = draws G.char
      val () = check "char stays in printable ASCII"
                 (List.all (fn c => Char.ord c >= 32 andalso Char.ord c <= 126)
                    chars)
      val () = check "char draws both ends of its range"
                 (hits (op =) chars #" " andalso hits (op =) chars #"~")
      val strings = draws G.string
      val () = check "string length stays in 0..7"
                 (List.all (fn s => String.size s <= 7) strings)
      val () = check "string draws every length"
                 (List.all (hits (op =) (List.map String.size strings))
                    [0, 1, 2, 3, 4, 5, 6, 7])
      val () = check "string characters are printable ASCII"
                 (List.all
                    (List.all (fn c => Char.ord c >= 32 andalso Char.ord c <= 126)
                     o String.explode)
                    strings)
      val lists = draws (G.list (G.intRange (0, 9)))
      val () = check "list length stays in 0..5"
                 (List.all (fn xs => List.length xs <= 5) lists)
      val () = check "list draws every length"
                 (List.all (hits (op =) (List.map List.length lists))
                    [0, 1, 2, 3, 4, 5])
      val () = check "list elements come from the element generator"
                 (List.all (List.all (fn n => n >= 0 andalso n <= 9)) lists)
      val () = check "list elements are not all alike"
                 (List.exists (fn xs => case xs of a :: b :: _ => a <> b
                                                | _ => false) lists)
      val pairs = draws (G.tuple2 (G.intRange (0, 3), G.bool))
      val () = check "tuple2 components stay in range"
                 (List.all (fn (n, _) => n >= 0 andalso n <= 3) pairs)
      val () = check "tuple2 components are independent"
                 (List.all (hits (op =) pairs)
                    [(0, false), (0, true), (3, false), (3, true)])
      val picked = draws (G.oneof [G.intRange (0, 9), G.intRange (100, 109),
                                   G.pure 500])
      val () = check "oneof draws only from its sub-generators"
                 (List.all (fn n => (n >= 0 andalso n <= 9)
                                    orelse (n >= 100 andalso n <= 109)
                                    orelse n = 500) picked)
      val () = check "oneof draws from every sub-generator"
                 (List.exists (fn n => n <= 9) picked
                  andalso List.exists (fn n => n >= 100 andalso n <= 109) picked
                  andalso hits (op =) picked 500)
      val chosen = draws (G.choose ["a", "b", "c"])
      val () = check "choose draws only listed elements"
                 (List.all (fn s => s = "a" orelse s = "b" orelse s = "c") chosen)
      val () = check "choose draws every element"
                 (List.all (hits (op =) chosen) ["a", "b", "c"])
      val () = check "choose from one element is constant"
                 (List.all (fn n => n = 4) (draws (G.choose [4])))

      val () = section "Gen: map / bind / pure"
      val () = check "pure ignores the seed"
                 (List.all (fn n => n = 42) (draws (G.pure 42)))
      val () = check "map applies the function to each draw"
                 (draws (G.map (fn n => 2 * n + 1) G.int)
                  = List.map (fn n => 2 * n + 1) ints)
      val () = check "map id draws what the generator draws"
                 (sameDraws (op =) (G.map (fn s => s) G.string, G.string))
      val bound = draws (G.bind (G.intRange (1, 3))
                           (fn n => G.map (fn c => (n, c))
                                      (G.intRange (10 * n, 10 * n + 9))))
      val () = check "bind feeds the first draw to the continuation"
                 (List.all (fn (n, c) => n >= 1 andalso n <= 3
                                         andalso c div 10 = n) bound)
      val () = check "bind draws every first value"
                 (List.all (hits (op =) (List.map #1 bound)) [1, 2, 3])
      val () = check "bind with pure draws the continuation's value"
                 (List.all (fn n => n = 9)
                    (draws (G.bind G.int (fn _ => G.pure 9))))
      val () = checkString "pure prints a placeholder" ("<?>", G.show (G.pure 1) 1)
      val () = checkString "map prints a placeholder"
                 ("<mapped>", G.show (G.map (fn n => n) G.int) 1)
      val () = checkString "bind prints a placeholder"
                 ("<bound>", G.show (G.bind G.int G.pure) 1)
      val () = checkString "oneof prints a placeholder"
                 ("<oneof>", G.show (G.oneof [G.int]) 1)
      val () = checkString "choose prints a placeholder"
                 ("<choose>", G.show (G.choose [1]) 1)
      val () = check "pure, map, bind, oneof and choose do not shrink"
                 (List.null (G.shrink (G.pure 5) 5)
                  andalso List.null (G.shrink (G.map (fn n => n) G.int) 5)
                  andalso List.null (G.shrink (G.bind G.int G.pure) 5)
                  andalso List.null (G.shrink (G.oneof [G.int]) 5)
                  andalso List.null (G.shrink (G.choose [1, 5]) 5))
      val () = checkString "a mapped counterexample is the placeholder"
                 ("<mapped>",
                  ceFor (G.map (fn n => 2 * n) (G.intRange (0, 10)))
                    (fn n => n < 0))

      val () = section "Gen: printers"
      val () = checkString "int" ("~12", G.show G.int ~12)
      val () = checkString "bool" ("true", G.show G.bool true)
      val () = checkString "real" ("0.25", G.show G.real R.r0_25)
      val () = checkString "char" ("#\"x\"", G.show G.char #"x")
      val () = checkString "char needing an escape"
                 ("#\"\\\"\"", G.show G.char #"\"")
      val () = checkString "string" ("\"a\\\\b\"", G.show G.string "a\\b")
      val () = checkString "list" ("[1,~2]", G.show (G.list G.int) [1, ~2])
      val () = checkString "empty list" ("[]", G.show (G.list G.int) [])
      val () = checkString "tuple2"
                 ("(1,\"a\")", G.show (G.tuple2 (G.int, G.string)) (1, "a"))
      val () = checkString "nested"
                 ("[(true,[#\"a\"])]",
                  G.show (G.list (G.tuple2 (G.bool, G.list G.char)))
                    [(true, [#"a"])])

      val () = section "Gen: Domain"
      val () = check "intRange (1, 0)" (raisesDomain (fn () => G.intRange (1, 0)))
      val () = check "oneof []"
                 (raisesDomain (fn () => G.oneof ([] : int G.t list)))
      val () = check "choose []"
                 (raisesDomain (fn () => G.choose ([] : int list)))

      val () = section "Prop: results in full"
      val bounded = P.forAll (G.intRange (0, 1000)) (fn n => n < 50)
      val () = checkString "a true property passes exactly numTests cases"
                 ("Passed 100",
                  showResult (P.check P.defaultSeed
                    (P.forAll (G.intRange (0, 100)) (fn n => n >= 0))))
      val () = checkInt "numTests" (100, P.numTests)
      val () = checkString "defaultSeed"
                 ("853C49E6748FEA9B", W.toString P.defaultSeed)
      val () = checkString "a failure carries counterexample, shrinks and seed"
                 ("Failed 50 after 7 shrinks, seed 853C49E6748FEA9B",
                  showResult (P.check P.defaultSeed bounded))
      val () = check "the seed reported is the seed given"
                 (case P.check 0w42 bounded of
                      P.Failed { counterexample, seed, ... } =>
                        seed = 0w42 andalso counterexample = "50"
                    | P.Passed _ => false)
      val () = check "a second run from the same seed gives the same result"
                 (P.check 0w42 bounded = P.check 0w42 bounded)
      val unshrunk =
        P.forAll (G.withShrink (fn _ => []) (G.tuple2 (G.int, G.string)))
          (fn _ => false)
      val () = check "different seeds draw different first cases"
                 (ceOf (P.check 0w1 unshrunk) <> ceOf (P.check 0w2 unshrunk)
                  andalso
                  G.sample (G.tuple2 (G.int, G.string)) (W.+ (0w1, gamma))
                  <> G.sample (G.tuple2 (G.int, G.string)) (W.+ (0w2, gamma)))
      val () = check "check agrees with the model on 50 seeds"
                 (List.all (fn s => agreesWithModel (config s)
                                      (G.intRange (0, 1000)) (fn n => n < 50))
                    (List.take (thousand, 50)))

      val () = section "Prop: counterexamples of the existing generators"
      val () = checkString "bool" ("true", ceFor G.bool not)
      val () = checkString "bool shrinks to false"
                 ("false", ceFor G.bool (fn _ => false))
      val () = checkString "tuple2 shrinks both components"
                 ("(10,\"4.\")",
                  ceFor (G.tuple2 (G.int, G.string))
                    (fn (a, s) => a < 10 orelse String.size s < 2))
      val () = checkString "string shrinks to the shortest failing length"
                 ("\"SE(\"", ceFor G.string (fn s => String.size s < 3))
      val () = checkString "string keeps the character that fails"
                 ("\"E\"",
                  ceFor G.string
                    (fn s => not (List.exists Char.isUpper (String.explode s))))
      val () = checkString "string shrinks to empty"
                 ("\"\"", ceFor G.string (fn _ => false))
      val () = checkString "a predicate that raises counts as false"
                 ("Failed 0 after 1 shrinks, seed 853C49E6748FEA9B",
                  showResult (P.check P.defaultSeed
                    (P.forAll G.int (fn n => 100 div (n mod 7) >= 0))))
      val () = check "an exception while sampling escapes check"
                 ((ignore (P.check P.defaultSeed
                     (P.forAll (G.map (fn n => 10 div n) (G.intRange (0, 3)))
                        (fn _ => true)));
                   false)
                  handle Div => true | _ => false)
      val () = check "string, tuple2 and list agree with the model"
                 (agreesWithModel (config P.defaultSeed) G.string
                    (fn s => String.size s < 3)
                  andalso
                  agreesWithModel (config P.defaultSeed)
                    (G.tuple2 (G.int, G.string))
                    (fn (a, s) => a < 10 orelse String.size s < 2)
                  andalso
                  agreesWithModel (config P.defaultSeed)
                    (G.list (G.intRange (0, 5)))
                    (fn xs => List.length xs <= 2))
    in
      ()
    end

  (* ---- The newer generators ---------------------------------------------- *)

  fun runMoreGenerators () =
    let
      val () = section "Gen: sample / shrink / show"
      val () = check "sample is a function of the seed"
                 (G.sample G.string 0w99 = G.sample G.string 0w99)
      val () = checkIntList "shrink of an int, simplest first"
                 ([0, 50, 75, 88, 94, 97, 99], G.shrink G.int 100)
      val () = checkIntList "shrink of a negative int"
                 ([0, ~4, ~6], G.shrink G.int ~7)
      val () = checkIntList "shrink of 0" ([], G.shrink G.int 0)
      val () = checkIntList "shrink stays inside the range"
                 ([11, 13], G.shrink (G.intRange (10, 20)) 14)
      val () = check "shrink of a list: removals, then elements"
                 (G.shrink (G.list G.int) [3, 1]
                  = [[1], [3], [0, 1], [2, 1], [3, 0]])

      val () = section "Gen.withShow / withShrink / imap"
      val evens = G.imap (fn n => 2 * n, fn m => m div 2) (G.intRange (0, 10))
      val () = check "imap draws the mapped values"
                 (draws evens
                  = List.map (fn n => 2 * n) (draws (G.intRange (0, 10))))
      val () = checkIntList "imap shrinks through the inverse"
                 ([0, 8, 12], G.shrink evens 14)
      val () = checkString "imap prints the pre-image" ("7", G.show evens 14)
      val () = checkString "an imap counterexample is shrunk"
                 ("4", ceFor evens (fn n => n < 7))
      val shownEvens = G.withShow Int.toString evens
      val () = checkString "withShow prints with the given function"
                 ("8", ceFor shownEvens (fn n => n < 7))
      val () = check "withShow keeps sampling and shrinking"
                 (draws shownEvens = draws evens
                  andalso G.shrink shownEvens 14 = G.shrink evens 14)
      val mapped = G.map (fn n => 2 * n) (G.intRange (0, 10))
      val () = checkString "withShow gives a mapped generator its printer"
                 ("14",
                  ceFor (G.withShow Int.toString (G.map (fn _ => 14) G.int))
                    (fn _ => false))
      val downByTwo =
        G.withShrink (fn n => if n >= 2 then [n - 2] else [])
          (G.withShow Int.toString mapped)
      val () = checkString "withShrink gives it a shrinker"
                 ("8", ceFor downByTwo (fn n => n < 7))
      val () = check "withShrink keeps sampling and printing"
                 (draws downByTwo = draws mapped
                  andalso G.show downByTwo 6 = "6")
      val () = checkIntList "withShrink replaces the shrinker"
                 ([], G.shrink (G.withShrink (fn _ => []) G.int) 100)
      val () = checkString "pure with a printer"
                 ("3", ceFor (G.withShow Int.toString (G.pure 3)) (fn _ => false))

      val () = section "Gen.union / elements / frequency"
      val low = G.intRange (0, 9) and high = G.intRange (100, 109)
      val () = check "union draws what oneof draws"
                 (sameDraws (op =) (G.union [low, high, G.pure 500],
                                    G.oneof [low, high, G.pure 500]))
      val () = checkString "union prints with the first printer"
                 ("105", G.show (G.union [low, high]) 105)
      val () = checkIntList "union offers every sub-generator's candidates"
                 (G.shrink low 105 @ G.shrink high 105,
                  G.shrink (G.union [low, high]) 105)
      val () = checkIntList "which here are"
                 ([0, 102, 104], G.shrink (G.union [low, high]) 105)
      val () = checkString "a union counterexample is shrunk"
                 ("100", ceFor (G.union [low, high]) (fn n => n < 50))
      val () = check "union []"
                 (raisesDomain (fn () => G.union ([] : int G.t list)))
      val letters = ["a", "b", "c", "d", "e"]
      val () = check "elements draws what choose draws"
                 (sameDraws (op =) (G.elements (fn s => s) letters,
                                    G.choose letters))
      val () = checkStringList "elements shrinks toward the head"
                 (["a", "c", "d"], G.shrink (G.elements (fn s => s) letters) "e")
      val () = checkStringList "the head does not shrink"
                 ([], G.shrink (G.elements (fn s => s) letters) "a")
      val () = checkStringList "a value outside the list does not shrink"
                 ([], G.shrink (G.elements (fn s => s) letters) "z")
      val () = checkString "elements prints with the given function"
                 ("<b>", G.show (G.elements (fn s => "<" ^ s ^ ">") letters) "b")
      val () = checkString "an elements counterexample is the earliest failing"
                 ("20",
                  ceFor (G.elements Int.toString [10, 20, 30, 40, 50])
                    (fn n => n < 20))
      val () = check "elements []"
                 (raisesDomain (fn () => G.elements Int.toString []))
      val weighted =
        draws (G.frequency [(0, G.pure 1), (9, G.pure 2), (1, G.pure 3)])
      val () = check "frequency never picks a zero weight"
                 (not (hits (op =) weighted 1))
      val () = check "frequency picks every positive weight"
                 (hits (op =) weighted 2 andalso hits (op =) weighted 3)
      val twos = count (fn n => n = 2) weighted
      val () = check "frequency follows the weights (9:1 gives 850..950 of 1,000)"
                 (twos >= 850 andalso twos <= 950)
      val () = check "equal weights draw what union draws"
                 (sameDraws (op =) (G.frequency [(1, low), (1, high)],
                                    G.union [low, high]))
      val () = checkString "frequency prints with the first live printer"
                 ("7", G.show (G.frequency [(0, G.pure 0), (2, low)]) 7)
      val () = checkString "a frequency counterexample is shrunk"
                 ("100",
                  ceFor (G.frequency [(1, low), (3, high)]) (fn n => n < 50))
      val () = check "frequency []"
                 (raisesDomain (fn () => G.frequency ([] : (int * int G.t) list)))
      val () = check "frequency with a negative weight"
                 (raisesDomain (fn () => G.frequency [(1, low), (~1, high)]))
      val () = check "frequency with only zero weights"
                 (raisesDomain (fn () => G.frequency [(0, low), (0, high)]))
      val () = check "frequency weights may sum past a 32-bit int"
                 (let val ns = draws (G.frequency [(2000000000, low),
                                                   (2000000000, high)])
                  in List.exists (fn n => n <= 9) ns
                     andalso List.exists (fn n => n >= 100) ns
                  end)

      val () = section "Gen.listOfRange / listOfLength / nonEmptyList"
      val digit = G.intRange (0, 9)
      val () = check "listOfRange (0, 5) draws what list draws"
                 (sameDraws (op =) (G.listOfRange (0, 5) digit, G.list digit))
      val ranged = draws (G.listOfRange (2, 4) digit)
      val () = check "listOfRange keeps the length in range"
                 (List.all (fn xs => List.length xs >= 2 andalso List.length xs <= 4)
                    ranged)
      val () = check "listOfRange draws every length"
                 (List.all (hits (op =) (List.map List.length ranged)) [2, 3, 4])
      val () = check "listOfRange never shrinks below the minimum"
                 (G.shrink (G.listOfRange (2, 4) digit) [1, 0]
                  = [[0, 0]]
                  andalso
                  G.shrink (G.listOfRange (2, 4) digit) [0, 0, 1]
                  = [[0, 1], [0, 1], [0, 0], [0, 0, 0]])
      val () = checkString "listOfRange shrinks to its minimum length"
                 ("[0,0]", ceFor (G.listOfRange (2, 4) digit) (fn _ => false))
      val long = draws (G.listOfRange (0, 40) digit)
      val () = check "listOfRange allows long lists"
                 (List.all (fn xs => List.length xs <= 40) long
                  andalso List.exists (fn xs => List.length xs > 30) long)
      val () = check "listOfLength draws exactly that length"
                 (List.all (fn xs => List.length xs = 3)
                    (draws (G.listOfLength 3 digit)))
      val () = check "listOfLength 0 draws the empty list"
                 (List.all List.null (draws (G.listOfLength 0 digit)))
      val () = checkString "listOfLength shrinks elements only"
                 ("[0,0,0]", ceFor (G.listOfLength 3 digit) (fn _ => false))
      val nonEmpty = draws (G.nonEmptyList digit)
      val () = check "nonEmptyList length stays in 1..5"
                 (List.all (fn xs => not (List.null xs) andalso List.length xs <= 5)
                    nonEmpty)
      val () = check "nonEmptyList draws every length"
                 (List.all (hits (op =) (List.map List.length nonEmpty))
                    [1, 2, 3, 4, 5])
      val () = checkString "nonEmptyList shrinks to one element"
                 ("[0]", ceFor (G.nonEmptyList digit) (fn _ => false))
      val () = check "listOfRange with a negative minimum"
                 (raisesDomain (fn () => G.listOfRange (~1, 3) digit))
      val () = check "listOfRange with lo > hi"
                 (raisesDomain (fn () => G.listOfRange (3, 2) digit))
      val () = check "listOfLength with a negative length"
                 (raisesDomain (fn () => G.listOfLength ~1 digit))

      val () = section "Gen.stringOfRange / stringOf / charRange"
      val () = check "stringOfRange (0, 7) draws what string draws"
                 (sameDraws (op =) (G.stringOfRange (0, 7), G.string))
      val () = check "stringOfRange shrinks as string does"
                 (G.shrink (G.stringOfRange (0, 7)) "zb!"
                  = G.shrink G.string "zb!")
      val sized = draws (G.stringOfRange (3, 12))
      val () = check "stringOfRange keeps the length in range"
                 (List.all (fn s => String.size s >= 3 andalso String.size s <= 12)
                    sized)
      val () = check "stringOfRange draws both end lengths"
                 (hits (op =) (List.map String.size sized) 3
                  andalso hits (op =) (List.map String.size sized) 12)
      val () = check "stringOfRange never shrinks below the minimum"
                 (List.all (fn s => String.size s = 3)
                    (G.shrink (G.stringOfRange (3, 12)) "xyz"))
      val () = check "stringOfRange agrees with the model"
                 (agreesWithModel (config P.defaultSeed) (G.stringOfRange (3, 12))
                    (fn s => String.size s < 5))
      val () = check "stringOfRange with a negative minimum"
                 (raisesDomain (fn () => G.stringOfRange (~1, 3)))
      val () = check "stringOfRange with lo > hi"
                 (raisesDomain (fn () => G.stringOfRange (4, 3)))
      val abc = G.charRange (#"a", #"c")
      val () = check "charRange stays in range and draws every character"
                 (let val cs = draws abc
                  in List.all (fn c => c >= #"a" andalso c <= #"c") cs
                     andalso List.all (hits (op =) cs) [#"a", #"b", #"c"]
                  end)
      val () = check "charRange reaches both ends of the whole type"
                 (let val cs = draws (G.charRange (Char.minChar, Char.maxChar))
                  in List.exists (fn c => Char.ord c < 8) cs
                     andalso List.exists (fn c => Char.ord c > 247) cs
                  end)
      val printable = G.charRange (#" ", #"~")
      val () = check "charRange over printable ASCII draws what char draws"
                 (sameDraws (op =) (printable, G.char))
      val () = checkString "charRange shrinks in the order a, A, 0, space"
                 ("aA0 ", String.implode (G.shrink printable #"q"))
      val () = checkString "a listed character shrinks to those before it"
                 ("aA", String.implode (G.shrink printable #"0"))
      val () = checkString "the simplest character does not shrink"
                 ("", String.implode (G.shrink printable #"a"))
      val () = checkString "outside the usual candidates, to the lower bound"
                 ("x", String.implode (G.shrink (G.charRange (#"x", #"z")) #"z"))
      val () = checkString "the lower bound does not shrink"
                 ("", String.implode (G.shrink (G.charRange (#"x", #"z")) #"x"))
      val () = checkString "a lower bound that is listed is not repeated"
                 ("a", String.implode (G.shrink (G.charRange (#"a", #"z")) #"q"))
      val () = checkString "a digit counterexample shrinks to 0"
                 ("#\"0\"", ceFor printable Char.isAlpha)
      val () = checkString "an upper-case counterexample shrinks to A"
                 ("#\"A\"", ceFor printable (not o Char.isUpper))
      val () = checkString "charRange escapes what it prints"
                 ("#\"\\n\"",
                  G.show (G.charRange (Char.minChar, Char.maxChar)) #"\n")
      val () = checkString "charRange prints high characters as decimal escapes"
                 ("#\"\\255\"",
                  G.show (G.charRange (Char.minChar, Char.maxChar)) #"\255")
      val () = check "charRange with lo > hi"
                 (raisesDomain (fn () => G.charRange (#"b", #"a")))
      val words = draws (G.stringOf abc)
      val () = check "stringOf uses the character generator"
                 (List.all (List.all (fn c => c >= #"a" andalso c <= #"c")
                            o String.explode) words)
      val () = check "stringOf length stays in 0..7 and draws every length"
                 (List.all (fn s => String.size s <= 7) words
                  andalso List.all (hits (op =) (List.map String.size words))
                            [0, 1, 2, 3, 4, 5, 6, 7])
      val () = check "stringOf char draws what string draws"
                 (sameDraws (op =) (G.stringOf G.char, G.string))
      val () = checkString "a stringOf counterexample shrinks its characters"
                 ("\"aaa\"", ceFor (G.stringOf printable) (fn s => String.size s < 3))

      val () = section "Gen.option / tuple3 / vector"
      val options = draws (G.option digit)
      val nones = count (fn x => not (Option.isSome x)) options
      val () = check "option draws NONE about one time in four (200..300 of 1,000)"
                 (nones >= 200 andalso nones <= 300)
      val () = check "option draws from the element generator"
                 (List.all (fn NONE => true | SOME n => n >= 0 andalso n <= 9)
                    options)
      val () = check "option shrinks to NONE first"
                 (G.shrink (G.option G.int) (SOME 4) = [NONE, SOME 0, SOME 2, SOME 3]
                  andalso List.null (G.shrink (G.option G.int) NONE))
      val () = checkString "option prints NONE" ("NONE", G.show (G.option G.int) NONE)
      val () = checkString "option prints SOME"
                 ("SOME ~3", G.show (G.option G.int) (SOME ~3))
      val () = checkString "a nested option is parenthesised"
                 ("SOME (SOME 3)",
                  G.show (G.option (G.option G.int)) (SOME (SOME 3)))
      val () = checkString "an option counterexample shrinks to NONE"
                 ("NONE", ceFor (G.option G.int) (fn _ => false))
      val () = checkString "an option counterexample shrinks inside SOME"
                 ("SOME 50",
                  ceFor (G.option (G.intRange (0, 1000)))
                    (fn NONE => true | SOME n => n < 50))
      val triples = draws (G.tuple3 (G.intRange (0, 1), G.bool, G.intRange (5, 6)))
      val () = check "tuple3 draws every combination"
                 (List.all (hits (op =) triples)
                    [(0, false, 5), (0, false, 6), (0, true, 5), (0, true, 6),
                     (1, false, 5), (1, false, 6), (1, true, 5), (1, true, 6)])
      val () = checkString "tuple3 prints its components"
                 ("(1,true,\"x\")",
                  G.show (G.tuple3 (G.int, G.bool, G.string)) (1, true, "x"))
      val () = check "tuple3 shrinks one component at a time"
                 (G.shrink (G.tuple3 (G.int, G.bool, G.int)) (1, true, 2)
                  = [(0, true, 2), (1, false, 2), (1, true, 0), (1, true, 1)])
      val () = checkString "a tuple3 counterexample is shrunk"
                 ("(0,0,~1)",
                  ceFor (G.tuple3 (G.int, G.int, G.int)) (fn (_, _, c) => c >= 0))
      val () = check "vector draws what list draws"
                 (List.map (Vector.foldr (op ::) []) (draws (G.vector digit))
                  = draws (G.list digit))
      val () = checkString "vector prints with #[...]"
                 ("#[1,2]", G.show (G.vector G.int) (Vector.fromList [1, 2]))
      val () = checkString "the empty vector"
                 ("#[]", G.show (G.vector G.int) (Vector.fromList []))
      val () = checkString "a vector counterexample is shrunk"
                 ("#[0,0,0]",
                  ceFor (G.vector digit) (fn v => Vector.length v <= 2))

      val () = section "Gen.word8 / bytes / word64"
      val octets = draws G.word8
      val () = check "word8 reaches both ends"
                 (List.exists (fn b => b < 0w4) octets
                  andalso List.exists (fn b => b > 0w251) octets)
      val () = check "word8 draws what intRange (0, 255) draws"
                 (List.map Word8.toInt octets = draws (G.intRange (0, 255)))
      val () = checkString "word8 prints as a word literal"
                 ("0wxFF", G.show G.word8 0w255)
      val () = checkString "word8 prints small values without padding"
                 ("0wx7", G.show G.word8 0w7)
      val () = check "word8 shrinks toward 0w0"
                 (G.shrink G.word8 0w8 = [0w0, 0w4, 0w6, 0w7]
                  andalso List.null (G.shrink G.word8 0w0))
      val () = checkString "a word8 counterexample shrinks to the boundary"
                 ("0wx80", ceFor G.word8 (fn b => b < 0w128))
      val blobs = draws (G.bytes (2, 4))
      val () = check "bytes keeps the length in range and draws every length"
                 (List.all (fn v => Word8Vector.length v >= 2
                                    andalso Word8Vector.length v <= 4) blobs
                  andalso List.all (hits (op =) (List.map Word8Vector.length blobs))
                            [2, 3, 4])
      val () = check "bytes (0, 0) draws the empty vector"
                 (List.all (fn v => Word8Vector.length v = 0)
                    (draws (G.bytes (0, 0))))
      val () = checkString "bytes prints in hex"
                 ("000AFF",
                  G.show (G.bytes (0, 4)) (Word8Vector.fromList [0w0, 0w10, 0w255]))
      val () = checkString "bytes prints the empty vector"
                 ("<empty>", G.show (G.bytes (0, 4)) (Word8Vector.fromList []))
      val () = checkString "a bytes counterexample shrinks to zeros"
                 ("000000",
                  ceFor (G.bytes (0, 8)) (fn v => Word8Vector.length v < 3))
      val () = checkString "bytes never shrinks below the minimum length"
                 ("0000", ceFor (G.bytes (2, 4)) (fn _ => false))
      val () = check "bytes with a negative minimum"
                 (raisesDomain (fn () => G.bytes (~1, 2)))
      val () = check "bytes with lo > hi" (raisesDomain (fn () => G.bytes (3, 2)))
      val wide = draws G.word64
      val () = check "word64 uses the high and the low bits"
                 (List.exists (fn w => W.>> (w, 0w63) = 0w1) wide
                  andalso List.exists (fn w => W.>> (w, 0w63) = 0w0) wide
                  andalso List.exists (fn w => W.andb (w, 0w1) = 0w1) wide
                  andalso List.exists (fn w => W.andb (w, 0w1) = 0w0) wide)
      val () = checkString "word64 prints as a word literal"
                 ("0wxFFFFFFFFFFFFFFFF", G.show G.word64 0wxFFFFFFFFFFFFFFFF)
      val () = check "word64 shrinks toward 0w0"
                 (G.shrink G.word64 0w8 = [0w0, 0w4, 0w6, 0w7]
                  andalso List.null (G.shrink G.word64 0w0))
      val () = check "every word64 candidate is below the value"
                 (List.all (fn w => List.all (fn c => W.< (c, w))
                                      (G.shrink G.word64 w)) wide)
      val () = checkString "a word64 counterexample shrinks to the boundary"
                 ("0wx3E8", ceFor G.word64 (fn w => W.< (w, 0w1000)))
      val () = checkString "the largest word shrinks to the boundary too"
                 ("0wx8000000000000000",
                  ceFor (G.withShrink (G.shrink G.word64)
                           (G.withShow (G.show G.word64)
                              (G.pure (0wxFFFFFFFFFFFFFFFF : W.word))))
                    (fn w => W.< (w, 0wx8000000000000000)))

      val () = section "Gen.intInfRange"
      fun pow2 k = IntInf.pow (2, k)
      val two64 = pow2 64
      fun big n = IntInf.fromInt n
      (* a word as a non-negative integer, a bit at a time *)
      fun ofWord (w : W.word) : IntInf.int =
        if w = 0w0 then 0
        else 2 * ofWord (W.>> (w, 0w1))
             + (if W.andb (w, 0w1) = 0w1 then 1 else 0)
      val () = check "draws what intRange draws when the bounds fit an int"
                 (List.map big (draws (G.intRange (~1000, 1000)))
                  = draws (G.intInfRange (~1000, 1000))
                  andalso
                  List.map big (draws (G.intRange (~2000000000, 2000000000)))
                  = draws (G.intInfRange (~2000000000, 2000000000)))
      val () = check "a range of one value is constant"
                 (List.all (fn n => n = pow2 100)
                    (draws (G.intInfRange (pow2 100, pow2 100))))
      val () = check "a full 64-bit range is the raw word"
                 (draws (G.intInfRange (0, two64 - 1)) = List.map ofWord wide)
      val () = check "a range of 2^64 values keeps its offset"
                 (draws (G.intInfRange (~5, two64 - 6))
                  = List.map (fn w => ofWord w - 5) wide)
      val justOver = draws (G.intInfRange (0, two64))
      val () = check "one value more than a word stays in range"
                 (List.all (fn n => n >= 0 andalso n <= two64) justOver)
      val () = check "and still spreads over the whole range"
                 (List.exists (fn n => n < pow2 63) justOver
                  andalso List.exists (fn n => n >= pow2 63) justOver)
      val threeWords = draws (G.intInfRange (0, 3 * two64 - 1))
      val () = check "a range of 3 * 2^64 values stays in range"
                 (List.all (fn n => n >= 0 andalso n < 3 * two64) threeWords)
      val () = check "and draws each third"
                 (List.all (hits (op =) (List.map (fn n => n div two64) threeWords))
                    [0, 1, 2])
      val thirds = count (fn n => n < two64) threeWords
      val () = check "about a third of the draws fall in the first third (283..383)"
                 (thirds >= 283 andalso thirds <= 383)
      val huge = draws (G.intInfRange (~(pow2 200), pow2 200))
      val () = check "a 201-bit range stays in range"
                 (List.all (fn n => n >= ~(pow2 200) andalso n <= pow2 200) huge)
      val () = check "and draws both signs and the top bit"
                 (List.exists (fn n => n < 0) huge
                  andalso List.exists (fn n => n > 0) huge
                  andalso List.exists (fn n => IntInf.abs n >= pow2 199) huge)
      val () = checkString "prints as an integer"
                 ("~340282366920938463463374607431768211456",
                  G.show (G.intInfRange (~(pow2 200), pow2 200)) (~(pow2 128)))
      val () = check "shrinks toward 0 by halving"
                 (G.shrink (G.intInfRange (~(pow2 200), pow2 200)) (pow2 70)
                  = 0 :: List.tabulate (70, fn i => pow2 70 - pow2 (69 - i)))
      val () = check "shrinks a negative value toward 0"
                 (G.shrink (G.intInfRange (~100, 100)) (~7) = [0, ~4, ~6])
      val () = check "shrink stays inside the range"
                 (G.shrink (G.intInfRange (10, 20)) 14 = [11, 13])
      val () = checkString "a counterexample shrinks to the boundary"
                 ("1000000000000000000000000000000",
                  ceFor (G.intInfRange (0, IntInf.pow (10, 40)))
                    (fn n => n < IntInf.pow (10, 30)))
      val () = checkString "a negative counterexample shrinks to ~1"
                 ("~1", ceFor (G.intInfRange (~(pow2 100), pow2 100))
                          (fn n => n >= 0))
      val () = check "intInfRange with lo > hi"
                 (raisesDomain (fn () => G.intInfRange (1, 0)))

      val () = section "Gen.realRange"
      val scaled = draws (G.realRange (R.n2, R.r3))
      val () = check "stays in range"
                 (List.all (fn r => r >= R.n2 andalso r <= R.r3) scaled)
      val () = check "draws from both ends of the range"
                 (List.exists (fn r => r < R.n1_5) scaled
                  andalso List.exists (fn r => r > R.r2_5) scaled)
      val () = check "realRange (0, 1) draws what real draws"
                 (sameDraws Real.== (G.realRange (R.r0, R.r1), G.real))
      val () = check "a range of one value is constant"
                 (List.all (fn r => Real.== (r, R.r0_1))
                    (draws (G.realRange (R.r0_1, R.r0_1))))
      val most = Real.maxFinite
      val extreme = draws (G.realRange (~most, most))
      val () = check "the widest range does not overflow"
                 (List.all Real.isFinite extreme
                  andalso List.exists (fn r => r < ~most / R.r2) extreme
                  andalso List.exists (fn r => r > most / R.r2) extreme)
      val anyReal = G.realRange (R.n1000, R.r1000)
      fun realList rs = String.concatWith " " (List.map (G.show anyReal) rs)
      val () = checkString "a fraction shrinks to 0, then to its whole part"
                 ("0 7", realList (G.shrink anyReal R.r7_5))
      val () = checkString "a negative fraction"
                 ("0 ~7", realList (G.shrink anyReal R.n7_5))
      val () = checkString "a whole number shrinks like an int"
                 ("0 50 75 88 94 97 99", realList (G.shrink anyReal R.r100))
      val () = checkString "0 does not shrink" ("", realList (G.shrink anyReal R.r0))
      val () = checkString "a small fraction shrinks to 0 only"
                 ("0", realList (G.shrink anyReal R.r0_25))
      val () = checkString "candidates stay inside the range"
                 ("7", realList (G.shrink (G.realRange (R.r5, R.r10)) R.r7_5))
      val () = checkString "a counterexample shrinks to the boundary"
                 ("50", ceFor (G.realRange (R.r0, R.r1000)) (fn r => r < R.r50))
      val () = checkString "a negative counterexample"
                 ("~50", ceFor anyReal (fn r => r > R.n50))
      val () = checkString "a fractional boundary is passed by one whole step"
                 ("1", ceFor (G.realRange (R.r0, R.r1000)) (fn r => r < R.r0_5))
      val inf = Real.posInf
      val () = check "realRange with lo > hi"
                 (raisesDomain (fn () => G.realRange (R.r1, R.r0)))
      val () = check "realRange with an infinite bound"
                 (raisesDomain (fn () => G.realRange (R.r0, inf))
                  andalso raisesDomain (fn () => G.realRange (~inf, R.r0)))
      val () = check "realRange with a NaN bound"
                 (raisesDomain (fn () => G.realRange (inf - inf, R.r1))
                  andalso raisesDomain (fn () => G.realRange (R.r0, inf - inf)))
    in
      ()
    end

  (* ---- checkWith, forAllShow, forAllUnit ---------------------------------- *)

  fun runProperties () =
    let
      val bounded = P.forAll (G.intRange (0, 1000)) (fn n => n < 50)
      val always = P.forAll G.int (fn _ => true)
      fun withCases n = { seed = P.defaultSeed, numTests = n, maxShrinks = unlimited }
      fun withBudget k = { seed = P.defaultSeed, numTests = 100, maxShrinks = k }
      fun showRun { result, testsRun } =
        showResult result ^ ", " ^ Int.toString testsRun ^ " run"

      val () = section "Prop.checkWith: number of cases"
      val () = checkString "no cases"
                 ("Passed 0, 0 run", showRun (P.checkWith (withCases 0) always))
      val () = checkString "no cases, even for a false property"
                 ("Passed 0, 0 run", showRun (P.checkWith (withCases 0) bounded))
      val () = checkString "one case"
                 ("Passed 1, 1 run", showRun (P.checkWith (withCases 1) always))
      val () = checkString "many cases"
                 ("Passed 2500, 2500 run",
                  showRun (P.checkWith (withCases 2500) always))
      val () = check "100 cases without a shrink limit is check"
                 (List.all
                    (fn s => #result (P.checkWith (config s) bounded)
                             = P.check s bounded)
                    (List.take (thousand, 50)))
      val rare = P.forAll (G.intRange (0, 999)) (fn n => n <> 777)
      val () = check "more cases find a rarer failure"
                 (case P.checkWith (withCases 10000) rare of
                      { result = P.Failed { counterexample, shrinks, ... }
                      , testsRun } =>
                        counterexample = "777" andalso shrinks = 0
                        andalso testsRun >= 1 andalso testsRun <= 10000
                    | _ => false)
      val () = check "testsRun is the index of the failing case"
                 (agreesWithModel (withCases 10000) (G.intRange (0, 999))
                    (fn n => n <> 777)
                  andalso
                  List.all (fn s => agreesWithModel (config s) (G.intRange (0, 999))
                                      (fn n => n < 900))
                    (List.take (thousand, 50)))
      val () = check "a failure in the last case is still found"
                 (let
                    val { testsRun, ... } = P.checkWith (withCases 10000) rare
                    val exact = { seed = P.defaultSeed, numTests = testsRun
                                , maxShrinks = unlimited }
                    val short = { seed = P.defaultSeed, numTests = testsRun - 1
                                , maxShrinks = unlimited }
                  in
                    showRun (P.checkWith exact rare)
                    = "Failed 777 after 0 shrinks, seed 853C49E6748FEA9B, "
                      ^ Int.toString testsRun ^ " run"
                    andalso
                    showRun (P.checkWith short rare)
                    = "Passed " ^ Int.toString (testsRun - 1) ^ ", "
                      ^ Int.toString (testsRun - 1) ^ " run"
                  end)

      val () = section "Prop.checkWith: shrink limit"
      val () = check "no shrinking reports the value as drawn"
                 (case (P.checkWith (withBudget 0) bounded,
                        model (withBudget 0) (G.intRange (0, 1000))
                          (fn n => n < 50)) of
                      ({ result = P.Failed { counterexample, shrinks, ... }, ... },
                       SOME (drawn, _, _)) =>
                        shrinks = 0 andalso counterexample = drawn
                        andalso counterexample <> "50"
                    | _ => false)
      val () = check "a limit of 3 stops after 3 steps"
                 (case P.checkWith (withBudget 3) bounded of
                      { result = P.Failed { shrinks, ... }, ... } => shrinks = 3
                    | _ => false)
      val () = check "every limit agrees with the model"
                 (List.all
                    (fn k => agreesWithModel (withBudget k) (G.intRange (0, 1000))
                               (fn n => n < 50))
                    [0, 1, 2, 3, 4, 5, 6, 7, 8, 100])
      val () = checkString "a limit that is not reached changes nothing"
                 ("Failed 50 after 7 shrinks, seed 853C49E6748FEA9B, 1 run",
                  showRun (P.checkWith (withBudget 7) bounded))
      val () = check "a limited counterexample still fails the property"
                 (List.all
                    (fn k =>
                       case P.checkWith (withBudget k) bounded of
                           { result = P.Failed { counterexample, ... }, ... } =>
                             (case Int.fromString counterexample of
                                  SOME n => n >= 50
                                | NONE => false)
                         | _ => false)
                    [0, 1, 2, 3, 4, 5, 6])

      val () = section "Prop.checkWith: Domain"
      val () = check "negative numTests"
                 (raisesDomain (fn () => P.checkWith (withCases ~1) always))
      val () = check "negative maxShrinks"
                 (raisesDomain (fn () => P.checkWith (withBudget ~1) always))

      val () = section "Prop.forAllShow"
      fun resultOf prop = showResult (P.check P.defaultSeed prop)
      val doubled = G.map (fn n => 2 * n) (G.intRange (0, 10))
      val () = checkString "prints with the given function"
                 ("Failed <50> after 7 shrinks, seed 853C49E6748FEA9B",
                  resultOf (P.forAllShow (G.intRange (0, 1000))
                              (fn n => "<" ^ Int.toString n ^ ">")
                              (fn n => n < 50)))
      val () = check "gives a mapped generator a printed counterexample"
                 (case P.check P.defaultSeed
                         (P.forAllShow doubled Int.toString (fn n => n < 0)) of
                      P.Failed { counterexample, ... } =>
                        (case Int.fromString counterexample of
                             SOME n => n mod 2 = 0 andalso n >= 0 andalso n <= 20
                           | NONE => false)
                    | _ => false)
      val () = checkString "a true property passes"
                 ("Passed 100",
                  resultOf (P.forAllShow G.int Int.toString (fn n => n = n)))
      val () = checkString "an exception in the predicate is named"
                 ("Failed 0 (raised Div) after 1 shrinks, seed 853C49E6748FEA9B",
                  resultOf (P.forAllShow G.int Int.toString
                              (fn n => 100 div (n mod 7) >= 0)))
      val () = checkString "where forAll gives no reason"
                 ("Failed 0 after 1 shrinks, seed 853C49E6748FEA9B",
                  resultOf (P.forAll G.int (fn n => 100 div (n mod 7) >= 0)))
      val () = checkString "an exception while generating is a counterexample"
                 ("Failed <exception Div while generating> after 0 shrinks, "
                  ^ "seed 853C49E6748FEA9B",
                  resultOf (P.forAllShow
                              (G.map (fn n => 10 div (n - n)) G.int)
                              Int.toString (fn _ => true)))

      val () = section "Prop.forAllUnit"
      val () = checkString "a body that returns passes"
                 ("Passed 100",
                  resultOf (P.forAllUnit G.int
                              (fn n => Test.assertEqInt (n + 0, n))))
      val () = checkString "the assertion's reason follows the counterexample"
                 ("Failed 50 (too big) after 7 shrinks, seed 853C49E6748FEA9B",
                  resultOf (P.forAllUnit (G.intRange (0, 1000))
                              (fn n => Test.assertMsg "too big" (n < 50))))
      val () = checkString "the reason is that of the shrunk value"
                 ("Failed 50 (expected 49, got 50) after 7 shrinks, "
                  ^ "seed 853C49E6748FEA9B",
                  resultOf (P.forAllUnit (G.intRange (0, 1000))
                              (fn n => Test.assertEqInt (Int.min (n, 49), n))))
      fun sorted (a :: b :: rest) = a <= b andalso sorted (b :: rest)
        | sorted _ = true
      val () = checkString "assertEq inside a property"
                 ("[1,0] (values differ)",
                  ceOf (P.check P.defaultSeed
                    (P.forAllUnit (G.list (G.intRange (0, 100)))
                       (fn xs => Test.assertEq (true, sorted xs)))))
      val () = checkString "an empty reason adds nothing"
                 ("50",
                  ceOf (P.check P.defaultSeed
                    (P.forAllUnit (G.intRange (0, 1000))
                       (fn n => if n < 50 then () else Test.fail ""))))
      val () = checkString "any other exception is named"
                 ("10 (raised Fail: boom)",
                  ceOf (P.check P.defaultSeed
                    (P.forAllUnit (G.intRange (0, 1000))
                       (fn n => if n < 10 then () else raise Fail "boom"))))
      val () = checkString "an exception while generating is a counterexample"
                 ("Failed <exception Fail: bad seed while generating> "
                  ^ "after 0 shrinks, seed 853C49E6748FEA9B",
                  resultOf (P.forAllUnit
                              (G.bind G.int (fn _ => raise Fail "bad seed"))
                              (fn (_ : int) => ())))
      val () = check "forAllUnit agrees with forAll on the counterexample"
                 (List.all
                    (fn s =>
                       ceOf (P.check s
                         (P.forAllUnit (G.list (G.intRange (0, 5)))
                            (fn xs => Test.assert (List.length xs <= 2))))
                       = ceOf (P.check s
                           (P.forAll (G.list (G.intRange (0, 5)))
                              (fn xs => List.length xs <= 2)))
                         ^ " (assertion failed)")
                    (List.filter
                       (fn s => isFail (P.check s
                                  (P.forAll (G.list (G.intRange (0, 5)))
                                     (fn xs => List.length xs <= 2))))
                       (List.take (thousand, 50))))
      val () = check "forAllUnit respects the shrink limit"
                 (case P.checkWith (withBudget 2)
                         (P.forAllUnit (G.intRange (0, 1000))
                            (fn n => Test.assert (n < 50))) of
                      { result = P.Failed { shrinks, ... }, ... } => shrinks = 2
                    | _ => false)
    in
      ()
    end

  (* ---- Laws every shrinker keeps ------------------------------------------ *)

  fun runShrinkLaws () =
    let
      fun holds prop = isPass (P.check P.defaultSeed prop)
      fun distinct eq xs =
        let fun go [] = true
              | go (x :: rest) =
                  not (List.exists (fn y => eq (x, y)) rest) andalso go rest
        in go xs end

      val () = section "Shrinking: candidates are smaller"
      val span = G.intRange (~1000000, 1000000)
      val () = check "an int candidate is strictly closer to 0"
                 (holds (P.forAll span
                    (fn n => List.all (fn c => Int.abs c < Int.abs n)
                               (G.shrink span n))))
      val () = check "int candidates are distinct and start with 0"
                 (holds (P.forAll span
                    (fn n =>
                       let val cs = G.shrink span n
                       in distinct (op =) cs
                          andalso (n = 0 andalso List.null cs
                                   orelse n <> 0 andalso List.hd cs = 0)
                       end)))
      val offset = G.intRange (250, 1000)
      val () = check "an int candidate stays inside the range"
                 (holds (P.forAll offset
                    (fn n => List.all (fn c => c >= 250 andalso c < n)
                               (G.shrink offset n))))
      val below = G.intRange (~1000, ~250)
      val () = check "also in a range below 0"
                 (holds (P.forAll below
                    (fn n => List.all (fn c => c <= ~250 andalso c > n)
                               (G.shrink below n))))
      (* ys is xs without one element *)
      fun dropsOne ([], _) = false
        | dropsOne (_ :: xs, []) = List.null xs
        | dropsOne (x :: xs, y :: ys) =
            (x = y andalso dropsOne (xs, ys)) orelse xs = y :: ys
      (* ys is xs with exactly one element moved closer to 0 *)
      fun lowersOne (xs, ys) =
        List.length xs = List.length ys
        andalso ListPair.all (fn (x, y) => x = y orelse Int.abs y < Int.abs x)
                  (xs, ys)
        andalso count (fn (x, y) => x <> y) (ListPair.zip (xs, ys)) = 1
      val intLists = G.list G.int
      val () = check "a list candidate is shorter or elementwise smaller"
                 (holds (P.forAll intLists
                    (fn xs => List.all (fn ys => dropsOne (xs, ys)
                                                 orelse lowersOne (xs, ys))
                                (G.shrink intLists xs))))
      val () = check "a list offers each removal first"
                 (holds (P.forAll intLists
                    (fn xs =>
                       let val n = List.length xs
                           val cs = G.shrink intLists xs
                       in List.length cs >= n
                          andalso List.all (fn ys => List.length ys = n - 1)
                                    (List.take (cs, n))
                       end)))
      val () = check "a string candidate is no longer than the string"
                 (holds (P.forAll G.string
                    (fn s => List.all (fn t => String.size t <= String.size s
                                               andalso t <> s)
                               (G.shrink G.string s))))
      val pairsOfInts = G.tuple2 (G.int, G.int)
      val () = check "a tuple2 candidate changes one component"
                 (holds (P.forAll pairsOfInts
                    (fn (a, b) =>
                       List.all (fn (a', b') =>
                                   (b' = b andalso Int.abs a' < Int.abs a)
                                   orelse
                                   (a' = a andalso Int.abs b' < Int.abs b))
                         (G.shrink pairsOfInts (a, b)))))
      val bigs = G.intInfRange (~(IntInf.pow (2, 90)), IntInf.pow (2, 90))
      val () = check "an intInfRange candidate is strictly closer to 0"
                 (holds (P.forAll bigs
                    (fn n => List.all (fn c => IntInf.abs c < IntInf.abs n)
                               (G.shrink bigs n))))
      val reals = G.realRange (R.n1e6, R.r1e6)
      val () = check "a realRange candidate is strictly closer to 0"
                 (holds (P.forAll reals
                    (fn r => List.all (fn c => Real.abs c < Real.abs r)
                               (G.shrink reals r))))
      val wholes = G.imap (Real.fromInt, Real.round) (G.intRange (~100000, 100000))
      val () = check "a whole real has the candidates of the int"
                 (holds (P.forAll wholes
                    (fn r => List.map Real.round (G.shrink reals r)
                             = G.shrink (G.intRange (~1000000, 1000000))
                                 (Real.round r))))
      val printable = G.charRange (#" ", #"~")
      val () = check "a charRange candidate has fewer candidates itself"
                 (List.all
                    (fn c =>
                       List.all (fn d => List.length (G.shrink printable d)
                                         < List.length (G.shrink printable c))
                         (G.shrink printable c))
                    (List.tabulate (95, fn i => Char.chr (32 + i))))
      val someInts = G.option G.int
      val () = check "an option candidate is NONE or a smaller SOME"
                 (holds (P.forAll someInts
                    (fn NONE => List.null (G.shrink someInts NONE)
                      | SOME n =>
                          List.all (fn NONE => true
                                     | SOME c => Int.abs c < Int.abs n)
                            (G.shrink someInts (SOME n)))))
      val blobs = G.bytes (2, 6)
      val () = check "a bytes candidate keeps the minimum length"
                 (holds (P.forAll blobs
                    (fn v => List.all (fn c => Word8Vector.length c >= 2
                                               andalso Word8Vector.length c
                                                       <= Word8Vector.length v)
                               (G.shrink blobs v))))

      val () = section "Shrinking: terminates within a bound"
      (* Each step at least halves the distance to the boundary, give or take
         rounding: 31 bits of range leave room for well under 64 steps. *)
      fun stepsFor seed gen pred =
        case P.checkWith { seed = seed, numTests = 100, maxShrinks = unlimited }
               (P.forAll gen pred) of
            { result = P.Failed { shrinks, ... }, ... } => shrinks
          | _ => 0
      fun maxOver f = List.foldl (fn (s, m) => Int.max (f s, m)) 0 thousand
      val wideInts = G.intRange (0, 2000000000)
      val worstInt = maxOver (fn s => stepsFor s wideInts (fn n => n < 1000))
      val () = check "an int over a 31-bit range: at most 64 steps on 1,000 seeds"
                 (worstInt >= 1 andalso worstInt <= 64)
      val () = check "and every one of them ends on the boundary"
                 (List.all
                    (fn s => ceOf (P.check s (P.forAll wideInts (fn n => n < 1000)))
                             = "1000")
                    thousand)
      val worstList =
        maxOver (fn s => stepsFor s (G.list (G.intRange (0, 1000)))
                           (fn xs => List.length xs <= 2))
      val () = check "a list of up to 5 ints: at most 2 removals and 3 * 10 steps"
                 (worstList >= 1 andalso worstList <= 32)
      val worstAlways =
        maxOver (fn s => stepsFor s (G.list (G.list G.string)) (fn _ => false))
      val () = check "an always-false property over nested lists: at most 5 steps"
                 (worstAlways <= 5)
      val worstBig =
        maxOver (fn s => stepsFor s
                           (G.intInfRange (0, IntInf.pow (2, 200)))
                           (fn n => n < IntInf.pow (10, 30)))
      val () = check "a 200-bit integer: at most 400 steps"
                 (worstBig >= 1 andalso worstBig <= 400)
      val worstReal =
        maxOver (fn s => stepsFor s (G.realRange (R.r0, R.r1e9))
                           (fn r => r < R.r1000))
      val () = check "a real below 1e9: at most 64 steps"
                 (worstReal >= 1 andalso worstReal <= 64)

      val () = section "Shrinking: the counterexample still fails"
      fun sorted (a :: b :: rest) = a <= b andalso sorted (b :: rest)
        | sorted _ = true
      fun parseList text =
        List.mapPartial Int.fromString
          (String.tokens (fn c => c = #"[" orelse c = #"]" orelse c = #",") text)
      val smallLists = G.list (G.intRange (0, 100))
      val failing =
        List.mapPartial
          (fn s => case P.check s (P.forAll smallLists sorted) of
                       P.Failed { counterexample, ... } => SOME counterexample
                     | P.Passed _ => NONE)
          thousand
      val () = check "sortedness fails from most of the 1,000 seeds"
                 (List.length failing > 900)
      val () = check "every reported list is unsorted"
                 (List.all (fn text => not (sorted (parseList text))) failing)
      val () = check "and every one is the minimal [1,0]"
                 (List.all (fn text => text = "[1,0]") failing)

      val () = section "Shrinking: minimal results"
      fun minimalAt k =
        ceFor (G.intRange (0, 1000)) (fn n => n < k) = Int.toString k
      val () = check "n < k gives k"
                 (List.all minimalAt [1, 2, 3, 50, 500, 900])
      val () = check "n > ~k gives ~k"
                 (List.all (fn k => ceFor (G.intRange (~1000, 0)) (fn n => n > ~k)
                                    = Int.toString (~k))
                    [1, 2, 50, 500, 900])
      val () = checkString "sortedness gives [1,0]"
                 ("[1,0]", ceFor smallLists sorted)
      val () = checkString "length <= 2 gives [0,0,0]"
                 ("[0,0,0]", ceFor smallLists (fn xs => List.length xs <= 2))
      val () = check "sum < 8 gives two elements that sum to 8"
                 (let
                    val xs = parseList (ceFor (G.list (G.intRange (0, 5)))
                                          (fn xs => List.foldl (op +) 0 xs < 8))
                  in List.length xs = 2 andalso List.foldl (op +) 0 xs = 8 end)
      (* Not [0,0]: lowering either element of [3,3] makes the list pass, so a
         shrinker that changes one element at a time stops there. *)
      val () = check "no duplicates gives two equal elements"
                 (case parseList (ceFor (G.list (G.intRange (0, 3)))
                                    (distinct (op =))) of
                      [a, b] => a = b
                    | _ => false)

      val () = section "Shrinking: imap, withShow and withShrink keep the laws"
      val same = G.imap (fn xs => xs, fn xs => xs) smallLists
      val () = check "imap with the identity has the same candidates"
                 (List.all (fn s => let val xs = G.sample smallLists s
                                    in G.shrink same xs = G.shrink smallLists xs end)
                    thousand)
      val () = check "and the same minimal results"
                 (ceFor same sorted = "[1,0]"
                  andalso ceFor same (fn xs => List.length xs <= 2) = "[0,0,0]")
      val negated = G.imap (fn n => ~n, fn n => ~n) (G.intRange (0, 1000))
      val () = check "an imap candidate is the image of a candidate"
                 (holds (P.forAll negated
                    (fn n => G.shrink negated n
                             = List.map ~ (G.shrink (G.intRange (0, 1000)) (~n)))))
      val () = checkString "a property over an imap is minimised"
                 ("50", ceFor negated (fn n => n > ~50))
      val shown = G.withShow (fn xs => Int.toString (List.length xs)) smallLists
      val () = check "withShow has the same candidates"
                 (List.all (fn s => let val xs = G.sample smallLists s
                                    in G.shrink shown xs = G.shrink smallLists xs end)
                    thousand)
      val () = checkString "and the same minimal result, printed its own way"
                 ("3", ceFor shown (fn xs => List.length xs <= 2))
      val reshrunk = G.withShrink (G.shrink smallLists) smallLists
      val () = check "withShrink with the generator's own shrinker changes nothing"
                 (List.all
                    (fn s => P.check s (P.forAll reshrunk sorted)
                             = P.check s (P.forAll smallLists sorted))
                    (List.take (thousand, 100)))
      val () = checkString "withShrink (fn _ => []) reports the value as drawn"
                 (G.show smallLists
                    (valOf (List.find (not o sorted)
                              (List.tabulate (100, fn i =>
                                 G.sample smallLists
                                   (W.+ (P.defaultSeed,
                                         W.* (W.fromInt (i + 1), gamma))))))),
                  ceFor (G.withShrink (fn _ => []) smallLists) sorted)
    in
      ()
    end

  (* ---- The report, line by line ------------------------------------------- *)

  fun runReports () =
    let
      fun pass () = ()
      fun lines parts = String.concat (List.map (fn l => l ^ "\n") parts)
      fun plain suites = #1 (capture Test.runWith everything suites)
      fun tap suites = #1 (capture Test.runTap14 everything suites)

      val () = section "runWith: transcripts"
      val allPass =
        [ Test.suite "alpha" [Test.test "one" pass, Test.test "two" pass]
        , Test.suite "beta" [Test.test "three" pass] ]
      val () = checkString "all tests pass"
                 (lines [ "# Suite: alpha", "ok 1 - one", "ok 2 - two"
                        , "# Suite: beta", "ok 3 - three", ""
                        , "3 passed, 0 failed" ],
                  plain allPass)
      val () = checkString "its summary"
                 ("3/0/0 ", showSummary (#2 (capture Test.runWith everything allPass)))
      val mixed =
        [ Test.suite "mixed"
            [ Test.test "good" pass
            , Test.test "bad" (fn () => Test.assert false)
            , Test.test "eq" (fn () => Test.assertEqInt (1, 2))
            , Test.test "str" (fn () => Test.assertEqString ("a\nb", "a\nc")) ] ]
      val () = checkString "passes and failures"
                 (lines [ "# Suite: mixed", "ok 1 - good"
                        , "not ok 2 - bad # assertion failed"
                        , "not ok 3 - eq # expected 1, got 2"
                        , "not ok 4 - str # expected \"a\\\\nb\", got \"a\\\\nc\" "
                          ^ "(first difference at index 2)"
                        , "", "1 passed, 3 failed" ],
                  plain mixed)
      val () = checkString "its summary lists the failures in order"
                 ("1/3/0 mixed/bad: assertion failed; "
                  ^ "mixed/eq: expected 1, got 2; "
                  ^ "mixed/str: expected \"a\\nb\", got \"a\\nc\" "
                  ^ "(first difference at index 2)",
                  showSummary (#2 (capture Test.runWith everything mixed)))
      val throwing =
        [ Test.suite "throws"
            [ Test.test "boom" (fn () => raise Fail "kaboom")
            , Test.test "div" (fn () => ignore (1 div 0))
            , Test.test "custom" (fn () => raise Custom) ] ]
      val () = checkString "unexpected exceptions carry their message"
                 (lines [ "# Suite: throws"
                        , "not ok 1 - boom # unexpected exception: Fail: kaboom"
                        , "not ok 2 - div # unexpected exception: Div"
                        , "not ok 3 - custom # unexpected exception: Custom"
                        , "", "0 passed, 3 failed" ],
                  plain throwing)
      val bounded = P.forAll (G.intRange (0, 1000)) (fn n => n < 50)
      val () = checkString "a failing propTest"
                 (lines [ "# Suite: props"
                        , "not ok 1 - bounded # property falsified: 50 "
                          ^ "(after 7 shrinks, seed 853C49E6748FEA9B)"
                        , "ok 2 - fine"
                        , "", "1 passed, 1 failed" ],
                  plain [ Test.suite "props"
                            [ Test.propTest "bounded" bounded
                            , Test.propTest "fine"
                                (P.forAll G.int (fn n => n = n)) ] ])
      val () = checkString "names and reasons that need escapes"
                 (lines [ "# Suite: s \\# 1\\nx"
                        , "not ok 1 - a\\nb \\# SKIP # want 1\\nok 2 - forged"
                        , "not ok 2 - c\\\\d # failed: TODO later"
                        , "not ok 3 - e # a\\rb \\# c"
                        , "", "0 passed, 3 failed" ],
                  plain [ Test.suite "s # 1\nx"
                            [ Test.test "a\nb # SKIP"
                                (fn () => Test.fail "want 1\nok 2 - forged")
                            , Test.test "c\\d" (fn () => Test.fail "TODO later")
                            , Test.test "e" (fn () => Test.fail "a\rb # c") ] ])
      val () = checkString "no suites"
                 ("\n0 passed, 0 failed\n", plain [])
      val () = checkString "an empty suite keeps its header"
                 (lines ["# Suite: empty", "", "0 passed, 0 failed"],
                  plain [Test.suite "empty" []])
      val () = check "every piece handed to emit ends its line"
                 (let
                    val pieces = ref []
                    val _ = Test.runWith
                              { emit = fn p => pieces := p :: !pieces
                              , filter = fn _ => true, failFast = false } mixed
                  in
                    List.length (!pieces) = 6
                    andalso List.all (String.isSuffix "\n") (!pieces)
                  end)

      val () = section "propTestWith"
      val custom = { seed = 0w42 : W.word, numTests = 500, maxShrinks = 3 }
      val expected =
        case model custom (G.intRange (0, 1000)) (fn n => n < 50) of
            SOME (ce, steps, index) =>
              "property falsified: " ^ ce ^ " (after " ^ Int.toString index
              ^ " tests, " ^ Int.toString steps ^ " shrinks, seed 2A)"
          | NONE => "<the model found no failure>"
      val () = checkString "the reason names the failing case and the seed"
                 (lines [ "# Suite: props"
                        , "not ok 1 - bounded # " ^ expected
                        , "ok 2 - fine"
                        , "not ok 3 - bad config # unexpected exception: Domain"
                        , "", "1 passed, 2 failed" ],
                  plain [ Test.suite "props"
                            [ Test.propTestWith custom "bounded" bounded
                            , Test.propTestWith custom "fine"
                                (P.forAll G.int (fn n => n = n))
                            , Test.propTestWith
                                { seed = 0w1, numTests = ~1, maxShrinks = 0 }
                                "bad config" bounded ] ])
      val () = checkString "with the default seed and no limit in reach"
                 ("property falsified: 50 (after 1 tests, 7 shrinks, "
                  ^ "seed 853C49E6748FEA9B)",
                  case #failures
                         (#2 (capture Test.runWith everything
                                [ Test.suite "props"
                                    [ Test.propTestWith
                                        { seed = P.defaultSeed, numTests = 100
                                        , maxShrinks = 1000 }
                                        "bounded" bounded ] ])) of
                      [{ reason, ... }] => reason
                    | _ => "<not one failure>")
      val () = checkString "a forAllUnit reason reaches the report"
                 (lines [ "# Suite: props"
                        , "not ok 1 - small # property falsified: 50 "
                          ^ "(expected true, got false) "
                          ^ "(after 7 shrinks, seed 853C49E6748FEA9B)"
                        , "", "0 passed, 1 failed" ],
                  plain [ Test.suite "props"
                            [ Test.propTest "small"
                                (P.forAllUnit (G.intRange (0, 1000))
                                   (fn n => Test.assertEqBool (true, n < 50))) ] ])

      val () = section "runWith: filter"
      val two =
        [ Test.suite "alpha" [ Test.test "one" pass
                             , Test.test "two" (fn () => Test.fail "no") ]
        , Test.suite "beta" [Test.test "one" pass, Test.test "three" pass]
        , Test.suite "empty" [] ]
      fun filtered f = capture Test.runWith { filter = f, failFast = false } two
      val () = checkString "by suite: the other suite is left out, numbers restart"
                 (lines [ "# Suite: beta", "ok 1 - one", "ok 2 - three"
                        , "# Suite: empty", "", "2 passed, 0 failed" ],
                  #1 (filtered (String.isPrefix "beta/")))
      val () = checkString "by test name across suites"
                 (lines [ "# Suite: alpha", "ok 1 - one"
                        , "# Suite: beta", "ok 2 - one"
                        , "# Suite: empty", "", "2 passed, 0 failed" ],
                  #1 (filtered (String.isSuffix "/one")))
      val () = checkString "the filter sees suite/name"
                 (lines [ "# Suite: alpha", "not ok 1 - two # no"
                        , "# Suite: empty", "", "0 passed, 1 failed" ],
                  #1 (filtered (fn path => path = "alpha/two")))
      val () = checkString "a filter that rejects everything"
                 (lines ["# Suite: empty", "", "0 passed, 0 failed"],
                  #1 (filtered (fn _ => false)))
      val () = checkString "filtered tests are not counted"
                 ("2/0/0 ", showSummary (#2 (filtered (String.isPrefix "beta/"))))
      val ran = ref ([] : string list)
      fun noting name = Test.test name (fn () => ran := name :: !ran)
      val _ = capture Test.runWith
                { filter = fn path => path <> "s/b", failFast = false }
                [Test.suite "s" [noting "a", noting "b", noting "c"]]
      val () = checkStringList "filtered tests are not run"
                 (["a", "c"], List.rev (!ran))

      val () = section "runWith: failFast"
      val () = ran := []
      val (stopText, stopSummary) =
        capture Test.runWith { filter = fn _ => true, failFast = true }
          [ Test.suite "first" [ noting "a"
                               , Test.test "b" (fn () => Test.fail "stop here")
                               , noting "c" ]
          , Test.suite "second" [noting "d"] ]
      val () = checkString "nothing is reported after the first failure"
                 (lines [ "# Suite: first", "ok 1 - a"
                        , "not ok 2 - b # stop here", "", "1 passed, 1 failed" ],
                  stopText)
      val () = checkStringList "nothing is run after the first failure"
                 (["a"], List.rev (!ran))
      val () = checkString "the summary counts what ran"
                 ("1/1/0 first/b: stop here", showSummary stopSummary)
      val () = checkString "failFast changes nothing when all pass"
                 (plain allPass,
                  #1 (capture Test.runWith { filter = fn _ => true, failFast = true }
                        allPass))

      val () = section "skip / todo / only"
      val () = ran := []
      val marked =
        [ Test.suite "marks"
            [ noting "plain"
            , Test.skip "not yet" (noting "later")
            , Test.skip "" (noting "bare")
            , Test.todo "soon" (Test.test "wip" (fn () => Test.assert false))
            , Test.todo "remove the mark" (noting "done")
            , Test.skip "see #12\nand more" (noting "escaped") ] ]
      val (markedText, markedSummary) = capture Test.runWith everything marked
      val () = checkString "the report carries SKIP and TODO directives"
                 (lines [ "# Suite: marks", "ok 1 - plain"
                        , "ok 2 - later # SKIP not yet"
                        , "ok 3 - bare # SKIP"
                        , "not ok 4 - wip # TODO soon"
                        , "ok 5 - done # TODO remove the mark"
                        , "ok 6 - escaped # SKIP see \\#12\\nand more"
                        , "", "2 passed, 0 failed, 4 skipped" ],
                  markedText)
      val () = checkString "skipped and failing todo tests are not failures"
                 ("2/0/4 ", showSummary markedSummary)
      val () = checkStringList "a skipped test is not run, a todo test is"
                 (["plain", "done"], List.rev (!ran))
      val () = ran := []
      val (onlyText, onlySummary) =
        capture Test.runWith everything
          [ Test.suite "first" [noting "a", Test.only (noting "b")]
          , Test.suite "second"
              [ noting "c"
              , Test.only (Test.test "d" (fn () => Test.fail "still fails"))
              , Test.only (Test.skip "broken" (noting "e"))
              , Test.skip "own reason" (noting "f") ] ]
      val () = checkString "only: every unmarked test is skipped"
                 (lines [ "# Suite: first", "ok 1 - a # SKIP not marked only"
                        , "ok 2 - b"
                        , "# Suite: second", "ok 3 - c # SKIP not marked only"
                        , "not ok 4 - d # still fails"
                        , "ok 5 - e # SKIP broken"
                        , "ok 6 - f # SKIP own reason"
                        , "", "1 passed, 1 failed, 4 skipped" ],
                  onlyText)
      val () = checkString "only: the summary"
                 ("1/1/4 second/d: still fails", showSummary onlySummary)
      val () = checkStringList "only: just the marked test ran"
                 (["b"], List.rev (!ran))
      val () = checkString "of skip and todo, the one applied last wins"
                 (lines [ "# Suite: s", "not ok 1 - a # TODO t"
                        , "ok 2 - b # SKIP s", "", "0 passed, 0 failed, 2 skipped" ],
                  plain [ Test.suite "s"
                            [ Test.todo "t" (Test.skip "s"
                                (Test.test "a" (fn () => Test.fail "x")))
                            , Test.skip "s" (Test.todo "t"
                                (Test.test "b" (fn () => Test.fail "x"))) ] ])
      val () = checkString "a filter is applied before only"
                 (lines ["# Suite: first", "ok 1 - a", "", "1 passed, 0 failed"],
                  #1 (capture Test.runWith
                        { filter = fn path => path = "first/a", failFast = false }
                        [ Test.suite "first" [noting "a", Test.only (noting "b")] ]))
      val () = checkString "a skipped propTest"
                 (lines [ "# Suite: s", "ok 1 - bounded # SKIP slow"
                        , "", "0 passed, 0 failed, 1 skipped" ],
                  plain [ Test.suite "s"
                            [Test.skip "slow" (Test.propTest "bounded" bounded)] ])
      val () = section "run: skipped tests on standard output"
      val skippedViaRun =
        Test.run [ Test.suite "marks"
                     [ Test.test "plain" pass
                     , Test.skip "not yet" (Test.test "later" pass)
                     , Test.todo "soon"
                         (Test.test "wip" (fn () => Test.assert false)) ] ]
      val () = checkBool "run returns true when nothing failed"
                 (true, skippedViaRun)

      val () = section "runTap14"
      val tapSuites =
        [ Test.suite "s"
            [ Test.test "good" pass
            , Test.test "bad" (fn () => Test.fail "want \"1\"\nnot\t2 \\ \001")
            , Test.skip "not yet" (Test.test "later" pass)
            , Test.todo "soon" (Test.test "wip" (fn () => Test.assert false))
            , Test.todo "remove the mark" (Test.test "done" pass) ]
        , Test.suite "t # 2" [Test.test "x: y # z" (fn () => raise Fail "kaboom")] ]
      val (tapText, tapSummary) = capture Test.runTap14 everything tapSuites
      val () = checkString "the whole document"
                 (lines [ "TAP version 14"
                        , "1..6"
                        , "ok 1 - s: good"
                        , "not ok 2 - s: bad"
                        , "  ---"
                        , "  message: \"want \\\"1\\\"\\nnot\\t2 \\\\ \\x01\""
                        , "  suite: \"s\""
                        , "  ..."
                        , "ok 3 - s: later # SKIP not yet"
                        , "not ok 4 - s: wip # TODO soon"
                        , "  ---"
                        , "  message: \"assertion failed\""
                        , "  suite: \"s\""
                        , "  ..."
                        , "ok 5 - s: done # TODO remove the mark"
                        , "not ok 6 - t \\# 2: x: y \\# z"
                        , "  ---"
                        , "  message: \"unexpected exception: Fail: kaboom\""
                        , "  suite: \"t # 2\""
                        , "  ..."
                        , "# passed: 2"
                        , "# failed: 2"
                        , "# skipped: 2" ],
                  tapText)
      val () = checkString "its summary is the plain run's"
                 (showSummary (#2 (capture Test.runWith everything tapSuites)),
                  showSummary tapSummary)
      val () = checkString "and reads"
                 ("2/2/2 s/bad: want \"1\"\nnot\t2 \\ \001; "
                  ^ "t # 2/x: y # z: unexpected exception: Fail: kaboom",
                  showSummary tapSummary)
      val () = checkString "all tests pass"
                 (lines [ "TAP version 14", "1..3", "ok 1 - alpha: one"
                        , "ok 2 - alpha: two", "ok 3 - beta: three"
                        , "# passed: 3", "# failed: 0", "# skipped: 0" ],
                  tap allPass)
      val () = checkString "no tests"
                 (lines [ "TAP version 14", "1..0"
                        , "# passed: 0", "# failed: 0", "# skipped: 0" ],
                  tap [])
      val () = checkString "the plan counts the tests the filter keeps"
                 (lines [ "TAP version 14", "1..2", "ok 1 - beta: one"
                        , "ok 2 - beta: three"
                        , "# passed: 2", "# failed: 0", "# skipped: 0" ],
                  #1 (capture Test.runTap14
                        { filter = String.isPrefix "beta/", failFast = false } two))
      val () = checkString "failFast bails out"
                 (lines [ "TAP version 14", "1..3", "ok 1 - alpha: one"
                        , "not ok 2 - alpha: two"
                        , "  ---", "  message: \"no\"", "  suite: \"alpha\"", "  ..."
                        , "Bail out! stopped at the first failure"
                        , "# passed: 1", "# failed: 1", "# skipped: 0" ],
                  #1 (capture Test.runTap14
                        { filter = fn path => path <> "beta/one", failFast = true }
                        two))
      val () = checkString "only, in TAP"
                 (lines [ "TAP version 14", "1..2"
                        , "ok 1 - s: a # SKIP not marked only", "ok 2 - s: b"
                        , "# passed: 1", "# failed: 0", "# skipped: 1" ],
                  tap [Test.suite "s" [Test.test "a" pass,
                                       Test.only (Test.test "b" pass)]])
      (* A structural check of the document, independent of the pinned text:
         the plan matches the number of test points, which are numbered from 1
         without gaps. *)
      val tapLinesOut = String.tokens (fn c => c = #"\n") tapText
      val points =
        List.filter (fn l => String.isPrefix "ok " l
                             orelse String.isPrefix "not ok " l) tapLinesOut
      fun numberOf line =
        let val rest = if String.isPrefix "not ok " line
                       then String.extract (line, 7, NONE)
                       else String.extract (line, 3, NONE)
        in Int.fromString rest end
      val () = check "test points are numbered 1..N and N is the plan"
                 (List.map numberOf points
                  = List.tabulate (List.length points, fn i => SOME (i + 1))
                  andalso List.nth (tapLinesOut, 1)
                          = "1.." ^ Int.toString (List.length points))
    in
      ()
    end

  (* ---- Found in review ---------------------------------------------------- *)

  fun runReviewed () =
    let
      val () = section "Gen.realRange: zeros"
      (* ~0.0 * (1 - u) + 0.0 * u is +0.0; Real.max and Real.min used to turn
         it into a different zero under each compiler. *)
      val zeros = draws (G.realRange (R.n0, R.r0))
      val () = check "between ~0.0 and 0.0 every draw is +0.0"
                 (List.all (fn r => Real.== (r, R.r0) andalso not (Real.signBit r))
                    zeros)
      val () = check "a draw is never outside its bounds"
                 (List.all (fn r => r >= R.n2 andalso r <= R.r3)
                    (draws (G.realRange (R.n2, R.r3)))
                  andalso List.all (fn r => Real.== (r, R.r0_1))
                            (draws (G.realRange (R.r0_1, R.r0_1))))

      val () = section "Shrinking: long lists"
      (* The candidates of a list as they were first written, element by
         index. The faster shrinker must offer the same ones in the same
         order. *)
      fun slowCandidates shrinkElem xs =
        let
          val n = List.length xs
          fun without i =
            List.mapPartial (fn (j, x) => if j = i then NONE else SOME x)
              (ListPair.zip (List.tabulate (n, fn k => k), xs))
          fun shrinkAt i =
            List.map (fn x' => List.tabulate (n, fn j =>
                                 if j = i then x' else List.nth (xs, j)))
              (shrinkElem (List.nth (xs, i)))
        in
          List.tabulate (n, without) @ List.concat (List.tabulate (n, shrinkAt))
        end
      val digit = G.intRange (0, 9)
      val upTo8 = G.listOfRange (0, 8) G.int
      val () = check "lists of up to 8 elements keep their candidates and order"
                 (List.all (fn s => let val xs = G.sample upTo8 s
                                    in G.shrink upTo8 xs
                                       = slowCandidates (G.shrink G.int) xs end)
                    thousand
                  andalso
                  List.all (fn s => let val xs = G.sample (G.list G.int) s
                                    in G.shrink (G.list G.int) xs
                                       = slowCandidates (G.shrink G.int) xs end)
                    thousand)
      val () = check "strings keep their candidates and order"
                 (List.all (fn s => let val t = G.sample G.string s
                                    in List.map String.explode (G.shrink G.string t)
                                       = slowCandidates (G.shrink G.char)
                                           (String.explode t) end)
                    thousand)
      val sixteen = List.tabulate (16, fn i => i)
      val longer = G.listOfRange (0, 100) digit
      val () = check "a longer list is first offered without runs of elements"
                 (List.take (G.shrink longer sixteen, 14)
                  = [ [8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7]
                    , [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
                    , [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15]
                    , [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15]
                    , [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] ]
                    @ List.tabulate (8, fn k =>
                        List.filter (fn i => i div 2 <> k) sixteen))
      val () = check "and then the candidates of a short list"
                 (List.drop (G.shrink longer sixteen, 14)
                  = slowCandidates (G.shrink digit) sixteen)
      val () = check "runs are not removed below the minimum length"
                 (List.all (fn ys => List.length ys >= 12)
                    (G.shrink (G.listOfRange (12, 100) digit) sixteen)
                  andalso
                  List.exists (fn ys => List.length ys = 12)
                    (G.shrink (G.listOfRange (12, 100) digit) sixteen))
      val () = check "an odd length leaves a shorter last run"
                 (List.take (G.shrink longer (List.tabulate (9, fn i => i)), 3)
                  = [[4, 5, 6, 7, 8], [0, 1, 2, 3, 8], [0, 1, 2, 3, 4, 5, 6, 7]])
      val halfOf = 160
      val longRun =
        P.checkWith { seed = P.defaultSeed, numTests = 100, maxShrinks = unlimited }
          (P.forAll (G.listOfRange (2 * halfOf, 4 * halfOf) (G.intRange (0, 100)))
             (fn xs => List.length xs < halfOf))
      val () = check "320..640 elements, always failing: 320 zeros are left"
                 (case #result longRun of
                      P.Failed { counterexample, ... } =>
                        counterexample
                        = "[" ^ String.concatWith ","
                                  (List.tabulate (2 * halfOf, fn _ => "0")) ^ "]"
                    | P.Passed _ => false)
      val () = check "in at most 400 steps: a few runs, then one per element"
                 (case #result longRun of
                      P.Failed { shrinks, ... } => shrinks <= 400
                    | P.Passed _ => false)
      val shortened =
        P.checkWith { seed = P.defaultSeed, numTests = 100, maxShrinks = unlimited }
          (P.forAll (G.listOfRange (0, 1000) (G.intRange (0, 100)))
             (fn xs => List.length xs < 3))
      val () = check "up to 1,000 elements, failing from 3 up: [0,0,0] in 40 steps"
                 (case #result shortened of
                      P.Failed { counterexample, shrinks, ... } =>
                        counterexample = "[0,0,0]" andalso shrinks <= 40
                    | P.Passed _ => false)
      val () = check "a long string shrinks the same way"
                 (case P.check P.defaultSeed
                         (P.forAll (G.stringOfRange (0, 1000))
                            (fn t => String.size t < 3)) of
                      P.Failed { counterexample, shrinks, ... } =>
                        String.size counterexample = 5 andalso shrinks <= 40
                    | P.Passed _ => false)
      val () = check "and so do long byte vectors"
                 (case P.check P.defaultSeed
                         (P.forAll (G.bytes (0, 1000))
                            (fn v => Word8Vector.length v < 3)) of
                      P.Failed { counterexample, shrinks, ... } =>
                        counterexample = "000000" andalso shrinks <= 40
                    | P.Passed _ => false)

      val () = section "Gen.union / frequency: whose printer"
      val first = G.withShow (fn _ => "first") digit
      val second = G.withShow (fn _ => "second") digit
      val third = G.withShow (fn _ => "third") digit
      val () = checkString "union prints with the first sub-generator's printer"
                 ("first", G.show (G.union [first, second, third]) 1)
      val () = checkString "frequency too"
                 ("first", G.show (G.frequency [(1, first), (5, second), (1, third)]) 1)
      val () = checkString "frequency skips sub-generators of weight 0"
                 ("second", G.show (G.frequency [(0, first), (5, second), (1, third)]) 1)

      val () = section "Gen.charRange: every candidate"
      val ascii = G.charRange (Char.minChar, #"~")
      val () = checkString "a, A, 0, space, then the lower bound"
                 ("aA0 \000", String.implode (G.shrink ascii #"q"))
      val () = checkString "space shrinks to a, A and 0"
                 ("aA0", String.implode (G.shrink ascii #" "))
      val () = checkString "the lower bound shrinks to all four"
                 ("aA0 ", String.implode (G.shrink ascii Char.minChar))
      val () = checkString "a control-character counterexample shrinks to space"
                 ("#\" \"", ceFor ascii Char.isGraph)

      val () = section "Gen.intInfRange: every bit of the top word"
      val two64 = IntInf.pow (2, 64)
      val top104 = draws (G.intInfRange (0, IntInf.pow (2, 104)))
      fun bit k n = (n div IntInf.pow (2, k)) mod 2 = 1
      val () = check "a 105-bit range stays in range"
                 (List.all (fn n => n >= 0 andalso n <= IntInf.pow (2, 104)) top104)
      val () = check "each of bits 0..103 is set in some draw and clear in another"
                 (List.all (fn k => List.exists (bit k) top104
                                    andalso List.exists (not o bit k) top104)
                    (List.tabulate (104, fn k => k)))
      val () = check "the same for a top word of 2^63 and more"
                 (let val ns = draws (G.intInfRange (0, IntInf.pow (2, 128) - 1))
                  in List.all (fn k => List.exists (bit k) ns
                                       andalso List.exists (not o bit k) ns)
                       (List.tabulate (128, fn k => k))
                  end)
      val () = check "about half the draws of the 105-bit range have bit 64 set"
                 (let val set = count (bit 64) top104
                  in set >= 425 andalso set <= 575 end)

      val () = section "runTap14: control characters in a reason"
      val (delText, _) =
        capture Test.runTap14 everything
          [Test.suite "s" [Test.test "del" (fn () => Test.fail "a\127b\031c\000d")]]
      val () = checkString "DEL and the other control characters are \\x escapes"
                 ("TAP version 14\n1..1\nnot ok 1 - s: del\n  ---\n"
                  ^ "  message: \"a\\x7Fb\\x1Fc\\x00d\"\n  suite: \"s\"\n  ...\n"
                  ^ "# passed: 0\n# failed: 1\n# skipped: 0\n",
                  delText)
      val () = check "no control character reaches the document"
                 (List.all (fn c => c = #"\n" orelse (Char.ord c >= 32
                                                      andalso Char.ord c <> 127))
                    (String.explode delText))
    in
      ()
    end

  fun run () =
    let
      val () = section "assert / assertMsg"
      val () = checkRaises "assert false raises" (fn () => Test.assert false)
      val () = check "assert true is silent"
                 ((Test.assert true; true) handle _ => false)
      val () = checkRaises "assertMsg false raises"
                 (fn () => Test.assertMsg "boom" false)
      val () = check "assertMsg true is silent"
                 ((Test.assertMsg "ok" true; true) handle _ => false)

      val () = section "assertEq / assertNeq"
      val () = check "assertEq equal is silent"
                 ((Test.assertEq (3, 3); true) handle _ => false)
      val () = checkRaises "assertEq differing raises"
                 (fn () => Test.assertEq (3, 4))
      val () = check "assertNeq differing is silent"
                 ((Test.assertNeq (3, 4); true) handle _ => false)
      val () = checkRaises "assertNeq equal raises"
                 (fn () => Test.assertNeq (3, 3))

      val () = section "assertNear"
      val () = check "near within epsilon is silent"
                 ((Test.assertNear (1.0, 1.05, 0.1); true) handle _ => false)
      val () = checkRaises "near outside epsilon raises"
                 (fn () => Test.assertNear (1.0, 1.5, 0.1))
      val () = check "near exact boundary is silent"
                 ((Test.assertNear (1.0, 1.5, 0.5); true) handle _ => false)

      val () = section "assertRaises"
      val () = check "assertRaises on raising thunk is silent"
                 ((Test.assertRaises (fn () => raise Fail "x"); true)
                  handle _ => false)
      val () = checkRaises "assertRaises on non-raising thunk raises"
                 (fn () => Test.assertRaises (fn () => 1))

      val () = section "run: pass/fail accounting"
      val allPass =
        Test.run [Test.suite "ok-suite"
                    [ Test.test "t1" (fn () => Test.assert true)
                    , Test.test "t2" (fn () => Test.assertEq (1, 1)) ]]
      val () = checkBool "run returns true when all pass" (true, allPass)

      val withFail =
        Test.run [Test.suite "mixed-suite"
                    [ Test.test "good" (fn () => Test.assert true)
                    , Test.test "bad"  (fn () => Test.assert false) ]]
      val () = checkBool "run returns false when one fails" (false, withFail)

      val raisesOther =
        Test.run [Test.suite "throws-suite"
                    [ Test.test "boom" (fn () => raise Fail "kaboom") ]]
      val () = checkBool "run returns false on non-TestFailure exn"
                 (false, raisesOther)

      val () = section "Prop: passing properties"
      val rPass = P.check P.defaultSeed
                    (P.forAll (P.Gen.intRange (0, 100)) (fn n => n >= 0))
      val () = check "true property passes" (isPass rPass)

      val rPassList =
        P.check P.defaultSeed
          (P.forAll (P.Gen.list (P.Gen.intRange (0, 9)))
             (fn xs => List.length (List.rev xs) = List.length xs))
      val () = check "list-reverse-length property passes" (isPass rPassList)

      val () = section "Prop: failing properties + reproducibility"
      (* Property that is false for some ints: n < 50 fails once n >= 50. *)
      val badProp = P.forAll (P.Gen.intRange (0, 1000)) (fn n => n < 50)
      val r1 = P.check P.defaultSeed badProp
      val r2 = P.check P.defaultSeed badProp
      val () = check "false property fails" (isFail r1)
      val () = check "same seed reproduces same counterexample"
                 (case (r1, r2) of
                      (Test.Prop.Failed a, Test.Prop.Failed b) =>
                        #counterexample a = #counterexample b
                    | _ => false)

      val () = section "Prop: shrinking"
      (* shrink an int counterexample toward the minimal failing value (50). *)
      val () = check "int counterexample shrinks to boundary"
                 (case r1 of
                      Test.Prop.Failed a => #counterexample a = "50"
                    | _ => false)

      (* A list property: "every list has length <= 2". The minimal failing
         counterexample is a length-3 list. *)
      val badList =
        P.forAll (P.Gen.list (P.Gen.intRange (0, 5)))
          (fn xs => List.length xs <= 2)
      val rL = P.check P.defaultSeed badList
      val () = check "list counterexample shrinks to minimal length"
                 (case rL of
                      Test.Prop.Failed a => #counterexample a = "[0,0,0]"
                    | _ => false)

      val () = section "Prop: shrinking negative ints"
      fun ceFor gen pred = ceOf (P.check P.defaultSeed (P.forAll gen pred))
      val () = checkString "negative int shrinks to ~1"
                 ("~1", ceFor P.Gen.int (fn n => n >= 0))
      val () = checkString "negative int shrinks to boundary"
                 ("~50", ceFor (P.Gen.intRange (~1000, 0)) (fn n => n > ~50))
      val () = checkString "all-negative range stays in range"
                 ("~10", ceFor (P.Gen.intRange (~20, ~10)) (fn _ => false))
      val () = checkString "negative list element shrinks"
                 ("[~1]", ceFor (P.Gen.list P.Gen.int)
                            (List.all (fn n => n >= 0)))
      val () = checkString "negative tuple component shrinks"
                 ("(0,~1)", ceFor (P.Gen.tuple2 (P.Gen.int, P.Gen.int))
                              (fn (_, b) => b >= 0))

      val () = section "Prop: wide intRange"
      val lo = ~2000000000 and hi = 2000000000
      val () = check "span wider than a 32-bit int stays in range"
                 (isPass (P.check P.defaultSeed
                    (P.forAll (P.Gen.intRange (lo, hi))
                       (fn n => n >= lo andalso n <= hi))))
      val () = checkString "wide range reaches the negative half"
                 ("~1", ceFor (P.Gen.intRange (lo, hi)) (fn n => n >= 0))
      val () = checkString "wide range reaches the upper half"
                 ("1000000001",
                  ceFor (P.Gen.intRange (lo, hi)) (fn n => n <= 1000000000))
      val () = check "every int"
                 (case (Int.minInt, Int.maxInt) of
                      (SOME a, SOME b) =>
                        isPass (P.check P.defaultSeed
                          (P.forAll (P.Gen.intRange (a, b))
                             (fn n => n >= a andalso n <= b)))
                    | _ => true)
      val () = checkRaises "intRange lo > hi raises"
                 (fn () => P.Gen.intRange (1, 0))

      val () = section "run: one line per result"
      fun line name reason = Test.resultLine (1, name, SOME reason)
      val () = checkString "plain failure is unchanged"
                 ("not ok 1 - t # boom", line "t" "boom")
      val () = checkString "newline in a reason is escaped"
                 ("not ok 1 - t # want 1\\nok 2 - forged",
                  line "t" "want 1\nok 2 - forged")
      val () = checkString "CR, backslash and hash in a reason are escaped"
                 ("not ok 1 - t # a\\rb\\\\c \\# TODO d",
                  line "t" "a\rb\\c # TODO d")
      val () = checkString "newline and directive in a name are escaped"
                 ("not ok 1 - a\\nb \\# SKIP # boom",
                  line "a\nb # SKIP" "boom")
      val () = checkString "TODO reason is not a directive"
                 ("not ok 1 - t # failed: TODO later", line "t" "TODO later")
      val () = checkString "skip reason is not a directive"
                 ("not ok 1 - t # failed:  skipped", line "t" " skipped")
      val () = checkString "passing name is escaped"
                 ("ok 12 - p \\# TODO", Test.resultLine (12, "p # TODO", NONE))

      val () = section "Prop: propTest integration"
      val passingViaRun =
        Test.run [Test.suite "prop-suite"
                    [ Test.propTest "non-negative squares"
                        (P.forAll (P.Gen.intRange (0, 100))
                           (fn n => n * n >= 0)) ]]
      val () = checkBool "propTest passes inside run" (true, passingViaRun)
      val failingViaRun =
        Test.run [Test.suite "prop-fail-suite"
                    [ Test.propTest "always-false"
                        (P.forAll (P.Gen.intRange (0, 10)) (fn _ => false)) ]]
      val () = checkBool "failing propTest fails inside run" (false, failingViaRun)
    in
      runAssertions ();
      runGenerators ();
      runMoreGenerators ();
      runProperties ();
      runShrinkLaws ();
      runReports ();
      runReviewed ()
    end
end
