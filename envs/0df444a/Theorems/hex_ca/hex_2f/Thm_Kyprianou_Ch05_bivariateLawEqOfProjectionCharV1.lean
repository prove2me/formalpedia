-- Prove2me | Theorems.hex_ca.hex_2f.Thm_Kyprianou_Ch05_bivariateLawEqOfProjectionCharV1
-- name    : Kyprianou.Ch05.bivariateLawEqOfProjectionCharV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:29:06.341056+00:00
-- url     : https://prove2.me/theorems/ca2f3848-aa94-4a3c-a46c-53ec5e56b0f0
-- title:
--   bivariateLawEqOfProjectionCharV1
-- statement:
--   Positive scalar projection characteristic functions identify a quadrant law.
-- source:
--   Kyprianou (2006), Chapter 5, Exercises 5.2 and 5.4

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateLawEqOfProjectionCharV1
    (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ z ∂μ, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (hchar : ∀ a b : ℝ, 0 < a → 0 < b → ∀ u : ℝ,
      charFun (μ.map (fun z => a*z.1+b*z.2)) u =
      charFun (ν.map (fun z => a*z.1+b*z.2)) u) : μ = ν := by sorry
