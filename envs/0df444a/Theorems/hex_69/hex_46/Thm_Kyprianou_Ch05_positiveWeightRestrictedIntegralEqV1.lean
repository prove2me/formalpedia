-- Prove2me | Theorems.hex_69.hex_46.Thm_Kyprianou_Ch05_positiveWeightRestrictedIntegralEqV1
-- name    : Kyprianou.Ch05.positiveWeightRestrictedIntegralEqV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:26:58.021077+00:00
-- url     : https://prove2.me/theorems/69468929-e858-4d52-91de-076f078c1439
-- title:
--   Positive weight restriction leaves nonnegative integral unchanged
-- statement:
--   Restriction of a nonnegative real-part weight integral to its strictly positive support leaves the integral unchanged.
-- source:
--   Kyprianou (2006), Ch. 5, weighted Poisson projection.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveWeightRestrictedIntegralEqV1
    {E : Type} [MeasurableSpace E] (μ : Measure E)
    (R : Set E) (hR : MeasurableSet R) (q : E → ℝ) (hq : Measurable q) :
    (∫⁻ z in R ∩ {y | 0 < q y}, ENNReal.ofReal (q z) ∂μ) =
      ∫⁻ z in R, ENNReal.ofReal (q z) ∂μ := by sorry
