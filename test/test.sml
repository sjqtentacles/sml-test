(* Tests for sml-test, the test framework itself.

   We exercise the framework using the legacy `Harness` (so the meta-tests do
   not depend on the thing under test). Assertions are checked by confirming a
   passing assertion is silent and a failing one raises `Test.TestFailure`;
   `run` is checked by invoking it on small in-memory suites and inspecting the
   returned boolean. *)

structure TestTests =
struct
  open Harness
  structure P = Test.Prop

  fun isPass (P.Passed _) = true
    | isPass _ = false
  fun isFail (P.Failed _) = true
    | isFail _ = false

  (* Everything `f` prints, captured by pointing stdOut at a string buffer. *)
  fun captured f =
    let
      val chunks = ref [] : string list ref
      val writer =
        TextPrimIO.WR
          { name = "capture", chunkSize = 1
          , writeVec = SOME (fn sl =>
              (chunks := CharVectorSlice.vector sl :: !chunks;
               CharVectorSlice.length sl))
          , writeArr = SOME (fn sl =>
              (chunks := CharArraySlice.vector sl :: !chunks;
               CharArraySlice.length sl))
          , writeVecNB = NONE, writeArrNB = NONE, block = NONE
          , canOutput = NONE, getPos = NONE, setPos = NONE, endPos = NONE
          , verifyPos = NONE, close = fn () => (), ioDesc = NONE }
      val () = TextIO.flushOut TextIO.stdOut
      val saved = TextIO.getOutstream TextIO.stdOut
      val () = TextIO.setOutstream
                 (TextIO.stdOut, TextIO.StreamIO.mkOutstream (writer, IO.NO_BUF))
      fun restore () =
        (TextIO.flushOut TextIO.stdOut; TextIO.setOutstream (TextIO.stdOut, saved))
      val () = f () handle e => (restore (); raise e)
    in
      restore (); String.concat (List.rev (!chunks))
    end

  fun ceOf (P.Failed { counterexample, ... }) = counterexample
    | ceOf (P.Passed _) = "<passed>"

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
      fun lineFor name reason =
        captured (fn () =>
          ignore (Test.run [Test.suite "s"
            [ Test.test name (fn () => Test.assertMsg reason false) ]]))
      fun expect line = "# Suite: s\n" ^ line ^ "\n\n0 passed, 1 failed\n"
      val () = checkString "plain failure is unchanged"
                 (expect "not ok 1 - t # boom", lineFor "t" "boom")
      val () = checkString "newline in a reason is escaped"
                 (expect "not ok 1 - t # want 1\\nok 2 - forged",
                  lineFor "t" "want 1\nok 2 - forged")
      val () = checkString "CR, backslash and hash in a reason are escaped"
                 (expect "not ok 1 - t # a\\rb\\\\c \\# TODO d",
                  lineFor "t" "a\rb\\c # TODO d")
      val () = checkString "newline and directive in a name are escaped"
                 (expect "not ok 1 - a\\nb \\# SKIP # boom",
                  lineFor "a\nb # SKIP" "boom")
      val () = checkString "TODO reason is not a directive"
                 (expect "not ok 1 - t # failed: TODO later",
                  lineFor "t" "TODO later")
      val () = checkString "skip reason is not a directive"
                 (expect "not ok 1 - t # failed:  skipped",
                  lineFor "t" " skipped")
      val () = checkString "passing name and suite name are escaped"
                 ("# Suite: x\\ny\nok 1 - p \\# TODO\n\n1 passed, 0 failed\n",
                  captured (fn () =>
                    ignore (Test.run [Test.suite "x\ny"
                      [ Test.test "p # TODO" (fn () => ()) ]])))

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
      ()
    end
end
