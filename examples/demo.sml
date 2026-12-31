(* demo.sml - exercise the assertion combinators, a direct Prop.check call,
   and a full suite run (TAP-like output). Deterministic: propTest always
   checks Prop.numTests cases from the fixed Prop.defaultSeed, so results and
   the "ok"/"not ok" report are identical on every run and both compilers.
   The second half shows a failing property with its reason, a run whose
   report is captured with runWith, and the same suite as TAP version 14. *)

structure T = Test

val () = print "=== sml-test demo ===\n\n"

val () = print "-- direct property check (Prop.check) --\n"
val nonNegProp =
  T.Prop.forAll (T.Prop.Gen.intRange (0, 100)) (fn n => n >= 0)
val () =
  case T.Prop.check T.Prop.defaultSeed nonNegProp of
      T.Prop.Passed n => print ("passed " ^ Int.toString n ^ " cases\n")
    | T.Prop.Failed { counterexample, shrinks, ... } =>
        print ("failed: " ^ counterexample ^ " (" ^ Int.toString shrinks ^ " shrinks)\n")

val () = print "\n-- suite run (assertions + a property test) --\n"

val arithmetic = T.suite "arithmetic" [
  T.test "addition"      (fn () => T.assertEq (4, 2 + 2)),
  T.test "assertMsg"     (fn () => T.assertMsg "should be positive" (3 > 0)),
  T.test "assertNeq"     (fn () => T.assertNeq (1, 2)),
  T.test "assertRaises"  (fn () => T.assertRaises (fn () => 1 div 0)),
  T.test "assertNear"    (fn () => T.assertNear (3.14159, 3.14160, 0.001))
]

val properties = T.suite "properties" [
  T.propTest "reverse twice is identity"
    (T.Prop.forAll (T.Prop.Gen.list T.Prop.Gen.int)
       (fn xs => List.rev (List.rev xs) = xs)),
  T.propTest "append length adds"
    (T.Prop.forAll (T.Prop.Gen.tuple2 (T.Prop.Gen.list T.Prop.Gen.int,
                                        T.Prop.Gen.list T.Prop.Gen.int))
       (fn (xs, ys) => List.length (xs @ ys) = List.length xs + List.length ys))
]

val allPassed = T.run [arithmetic, properties]
val () = print ("\nall passed? " ^ Bool.toString allPassed ^ "\n")

(* ---- The report in the caller's hands ---------------------------------- *)

val () = print "\n-- a failing property, with the reason (Prop.forAllUnit) --\n"
fun sorted (a :: b :: rest) = a <= b andalso sorted (b :: rest)
  | sorted _ = true
val sortedProp =
  T.Prop.forAllUnit (T.Prop.Gen.list (T.Prop.Gen.intRange (0, 100)))
    (fn xs => T.assertMsg "not sorted" (sorted xs))
val () =
  case T.Prop.checkWith
         { seed = T.Prop.defaultSeed, numTests = 1000, maxShrinks = 100 }
         sortedProp of
      { result = T.Prop.Passed n, ... } =>
        print ("passed " ^ Int.toString n ^ " cases\n")
    | { result = T.Prop.Failed { counterexample, shrinks, ... }, testsRun } =>
        print ("case " ^ Int.toString testsRun ^ " failed: " ^ counterexample
               ^ " (" ^ Int.toString shrinks ^ " shrinks)\n")

val () = print "\n-- a captured run (runWith), then the same suite as TAP 14 --\n"

val parsing = T.suite "parsing" [
  T.test "digits"   (fn () => T.assertEqInt (42, valOf (Int.fromString "42"))),
  T.test "greeting" (fn () => T.assertEqString ("hello", "hallo")),
  T.test "bytes"    (fn () =>
    T.assertBytes (Word8Vector.fromList [0w1, 0w2],
                   Word8Vector.fromList [0w1, 0w3])),
  T.skip "needs a network" (T.test "fetch" (fn () => ())),
  T.todo "hex input" (T.test "hex" (fn () =>
    T.assertEqInt (255, valOf (Int.fromString "0xff")))),
  T.propTestWith { seed = 0w7, numTests = 50, maxShrinks = 100 } "round trip"
    (T.Prop.forAllUnit (T.Prop.Gen.intRange (0, 1000000))
       (fn n => T.assertEqInt (n, T.assertSome (Int.fromString (Int.toString n)))))
]

val report = ref []
val summary =
  T.runWith { emit = fn piece => report := piece :: !report
            , filter = fn _ => true, failFast = false } [parsing]
val () = print (String.concat (List.rev (!report)))
val () =
  List.app (fn { suite, name, reason } =>
              print ("failed: " ^ suite ^ "/" ^ name ^ "\n"))
    (#failures summary)

val () = print "\n"
val _ = T.runTap14 { emit = print, filter = fn _ => true, failFast = false }
          [parsing]
