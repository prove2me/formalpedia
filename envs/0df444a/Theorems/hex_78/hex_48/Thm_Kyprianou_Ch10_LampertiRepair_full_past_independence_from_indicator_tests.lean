-- Prove2me | Theorems.hex_78.hex_48.Thm_Kyprianou_Ch10_LampertiRepair_full_past_independence_from_indicator_tests
-- name    : Kyprianou.Ch10.LampertiRepair.full_past_independence_from_indicator_tests
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:35:25.443246+00:00
-- url     : https://prove2.me/theorems/78480bbc-cd9b-51e5-a493-16dc703eff51
-- title:
--   Indicator tests determine independence of the full observed past and future
-- statement:
--   Use rectangular events and the probability mass of the certain past event to recover the future law and factorization.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.full_past_independence_from_indicator_tests {D S V : Type*} [MeasurableSpace D] [MeasurableSpace S] [MeasurableSpace V]
    (P : Measure D) [IsProbabilityMeasure P] (R : Measure V) [SFinite R]
    (past : D → S) (future : D → V) (hp : Measurable past) (hf : Measurable future)
    (hTest : ∀ A : Set D, (A = univ ∨ ∃ B, MeasurableSet B ∧ A = past ⁻¹' B) →
      P.map (fun w => (A.indicator (fun _ : D => (1 : ℝ)) w,future w)) =
        (P.map (A.indicator (fun _ : D => (1 : ℝ)))).prod R) :
    IndepFun past future P ∧ P.map future = R := by sorry
