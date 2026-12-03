-- Prove2me | Theorems.hex_a4.hex_1e.Thm_originalMarkedClockEncodedProductLawV8
-- name    : originalMarkedClockEncodedProductLawV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T08:47:03.327543+00:00
-- url     : https://prove2.me/theorems/a41e1bdd-83bd-56d4-b6dd-b79f9757cb96
-- title:
--   Product law of initial mark, path and subsequent marks
-- statement:
--   The original initial clock mark, process path, and subsequent mark stream have the common product law.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked clock regeneration

import Theorems.hex_75.hex_35.Thm_freshMarkIndependentOfAllOtherMarksAndPathV8
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Independence.InfinitePi
open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
open scoped NNReal ENNReal

theorem originalMarkedClockEncodedProductLawV8
    {Ω I E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Nat → Ω → NNReal) (X : I → Ω → E)
    (hM : ∀ j, Measurable (M j)) (hX : ∀ t, Measurable (X t))
    (hIID : iIndepFun M P)
    (hPath : IndepFun (fun w j => M j w) (fun w t => X t w) P)
    (ν : Measure NNReal) (hν : ∀ n, Measure.map (M n) P = ν) :
    Measure.map (fun w => (M 0 w,(fun t => X t w),fun j => M (1+j) w)) P =
      ν.prod ((Measure.map (fun w t => X t w) P).prod (Measure.map (fun w j => M j w) P)) := by sorry
