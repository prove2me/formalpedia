-- Prove2me | Theorems.hex_bb.hex_ef.Thm_Kyprianou_Ch05_weightedPositivePushforwardFullIntegralV1
-- name    : Kyprianou.Ch05.weightedPositivePushforwardFullIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:06:44.333185+00:00
-- url     : https://prove2.me/theorems/bbefe5d6-721b-5448-af22-6d40f29b4ac4
-- title:
--   Positive pushforward integral with zero fibre
-- statement:
--   Under almost everywhere nonnegative weights, a complex integrand vanishing at zero integrates over the positive pushforward exactly as over the whole original measure.
-- source:
--   Kyprianou (2006), Ch. 5, bivariate marginal-law identification.

import Theorems.hex_8e.hex_cf.Thm_Kyprianou_Ch05_weightedPositivePushforwardIntegralV1
open MeasureTheory ProbabilityTheory Set Filter Complex Topology
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.weightedPositivePushforwardFullIntegralV1
    {E : Type} [MeasurableSpace E] (Pi : Measure E)
    (q : E → ℝ) (hq : Measurable q) (hpos : ∀ᵐ z ∂Pi, 0 ≤ q z)
    (f : ℝ → ℂ) (hf : Measurable f) (hzero : f 0 = 0) :
    (∫ y in Ioi (0 : ℝ), f y ∂(Pi.map q)) = ∫ z, f (q z) ∂Pi := by sorry
