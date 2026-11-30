-- Prove2me | Theorems.hex_a9.hex_ab.Thm_Kyprianou_Ch05_weightedIntegralLinearV1
-- name    : Kyprianou.Ch05.weightedIntegralLinearV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:29:01.986313+00:00
-- url     : https://prove2.me/theorems/a9ab041f-27f0-4ad5-a4a9-05be1a4d1f37
-- title:
--   weightedIntegralLinearV1
-- statement:
--   Finite nonnegative weighted integrals commute with positive linear combinations.
-- source:
--   Kyprianou (2006), Chapter 5, Exercises 5.2 and 5.4

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.weightedIntegralLinearV1
    {E : Type} [MeasurableSpace E] (μ : Measure E)
    (q r : E → ℝ) (hq : Measurable q) (hr : Measurable r)
    (hqpos : ∀ᵐ z ∂μ, 0 ≤ q z) (hrpos : ∀ᵐ z ∂μ, 0 ≤ r z)
    (hqfin : (∫⁻ z, ENNReal.ofReal (q z) ∂μ) < ⊤)
    (hrfin : (∫⁻ z, ENNReal.ofReal (r z) ∂μ) < ⊤)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫⁻ z, ENNReal.ofReal (a*q z+b*r z) ∂μ).toReal =
      a*(∫⁻ z, ENNReal.ofReal (q z) ∂μ).toReal +
      b*(∫⁻ z, ENNReal.ofReal (r z) ∂μ).toReal := by sorry
