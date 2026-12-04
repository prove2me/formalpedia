-- Prove2me | Theorems.hex_5a.hex_7e.Thm_independentNonnegativeCountAndPastIndicatorMomentV1
-- name    : independentNonnegativeCountAndPastIndicatorMomentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:07:04.976285+00:00
-- url     : https://prove2.me/theorems/5a7e6231-ff06-5ed9-aa50-b0dac8f9cc91
-- title:
--   A future count independent of a past event has the factorized moment
-- statement:
--   For a nonnegative measurable count independent of the indicator of a measurable event, the expected count restricted to that event is the unconditional expected count times the event's probability, including infinite values.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem independentNonnegativeCountAndPastIndicatorMomentV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (N : Ω → ENNReal) (A : Set Ω) (hN : Measurable N) (hA : MeasurableSet A)
    (hi : IndepFun N (A.indicator (fun _ => (1 : ENNReal))) P) :
    (∫⁻ w, N w * A.indicator (fun _ => (1 : ENNReal)) w ∂P) =
      (∫⁻ w, N w ∂P) * P A := by sorry
