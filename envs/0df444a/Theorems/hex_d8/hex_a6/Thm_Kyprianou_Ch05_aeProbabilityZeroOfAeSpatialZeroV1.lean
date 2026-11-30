-- Prove2me | Theorems.hex_d8.hex_a6.Thm_Kyprianou_Ch05_aeProbabilityZeroOfAeSpatialZeroV1
-- name    : Kyprianou.Ch05.aeProbabilityZeroOfAeSpatialZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:33:40.300525+00:00
-- url     : https://prove2.me/theorems/d8a6ec25-1800-52fe-90cf-864cfb0ecf23
-- title:
--   Reverse null sections by Tonelli
-- statement:
--   Tonelli in both coordinate orders and the zero-integral criterion.
-- source:
--   Kyprianou (2006), Exercise 5.9; supporting lemma for M25.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.aeProbabilityZeroOfAeSpatialZeroV1
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set (Ω × ℝ))
    (hA : MeasurableSet A)
    (hsec : ∀ᵐ ω ∂P, volume (Prod.mk ω ⁻¹' A) = 0)
    (hm : Measurable fun z : ℝ =>
      P ((fun ω => (ω, z)) ⁻¹' A)) :
    ∀ᵐ z ∂(volume : Measure ℝ),
      P ((fun ω => (ω, z)) ⁻¹' A) = 0 := by sorry
