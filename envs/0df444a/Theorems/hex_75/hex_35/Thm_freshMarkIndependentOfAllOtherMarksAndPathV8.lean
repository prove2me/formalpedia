-- Prove2me | Theorems.hex_75.hex_35.Thm_freshMarkIndependentOfAllOtherMarksAndPathV8
-- name    : freshMarkIndependentOfAllOtherMarksAndPathV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T08:16:03.910412+00:00
-- url     : https://prove2.me/theorems/7535e1ca-6345-5d88-8d54-db268fbb08ae
-- title:
--   A fresh mark is independent of the whole path and the other marks
-- statement:
--   For an independent mark sequence independent of an entire process path, each single fresh mark is independent of the joint information comprising all the other marks and the whole path.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked clock regeneration

import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Independence.InfinitePi
open MeasureTheory ProbabilityTheory MeasurableSpace Set
set_option autoImplicit false
open scoped NNReal ENNReal

theorem freshMarkIndependentOfAllOtherMarksAndPathV8
    {Ω I E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Nat → Ω → NNReal) (X : I → Ω → E)
    (hM : ∀ j, Measurable (M j)) (hX : ∀ t, Measurable (X t))
    (hIID : iIndepFun M P)
    (hPath : IndepFun (fun w j => M j w) (fun w t => X t w) P)
    (n : Nat) :
    IndepFun (fun w => ((fun j : {j : Nat // j ≠ n} => M j.val w), (fun t => X t w))) (M n) P := by sorry
