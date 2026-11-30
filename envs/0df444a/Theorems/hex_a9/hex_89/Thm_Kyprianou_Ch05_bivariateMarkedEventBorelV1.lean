-- Prove2me | Theorems.hex_a9.hex_89.Thm_Kyprianou_Ch05_bivariateMarkedEventBorelV1
-- name    : Kyprianou.Ch05.bivariateMarkedEventBorelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:43:33.787375+00:00
-- url     : https://prove2.me/theorems/a989dcbb-949f-49e3-a5d0-c7ac3ae194a8
-- title:
--   Borel bivariate marked crossing conditions at a measurable clock
-- statement:
--   For any measurable path clock and measurable mark sets there exists a measurable event agreeing with the bivariate marked crossing conditions on all monotone right-continuous path pairs.
-- source:
--   Kyprianou (2006), Ch. 5, Exercise 5.4.

import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateMarkedEventBorelV1
    (u : (NNReal → ℝ × ℝ) → ENNReal) (hu : Measurable u)
    (x : ℝ) (T S B A : Set ℝ)
    (hT : MeasurableSet T) (hS : MeasurableSet S) (hB : MeasurableSet B) (hA : MeasurableSet A) :
    ∃ C : Set (NNReal → ℝ × ℝ), MeasurableSet C ∧
      ∀ f g : NNReal → ℝ, Monotone f → Monotone g →
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t, ContinuousWithinAt g (Ici t) t) →
        let W : NNReal → ℝ × ℝ := fun t => (f t,g t)
        let t := (u W).toNNReal
        (W ∈ C ↔ 0 < t ∧ g t > x ∧ Function.leftLim g t ∈ Icc (0 : ℝ) x ∧
          g t-x ∈ A ∧ x-Function.leftLim g t ∈ B ∧
          f t-Function.leftLim f t ∈ T ∧ Function.leftLim f t ∈ S) := by sorry
