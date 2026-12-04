-- Prove2me | Theorems.hex_60.hex_f3.Thm_rogozinProductMeasurePositiveKernelIntegralV1
-- name    : rogozinProductMeasurePositiveKernelIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:59:08.113578+00:00
-- url     : https://prove2.me/theorems/60f34e14-740e-5bd2-8228-1c378a70da9a
-- title:
--   Product sections integrated against the positive shifted marginal
-- statement:
--   Use Tonelli to integrate conditional event probabilities over the first coordinate. The section vanishes outside the positive shifted half-line, and the remaining probability becomes a real integral against the mapped restriction.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.7

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem rogozinProductMeasurePositiveKernelIntegralV1 {T : Type} [MeasurableSpace T]
    (M : Measure ℝ) [IsFiniteMeasure M] (N : Measure T) [IsProbabilityMeasure N]
    (A : Set (ℝ × T)) (hA : MeasurableSet A)
    (x : ℝ) (k : ℝ → ℝ)
    (hK : ∀ i : ℝ, N ((fun f : T => (i,f)) ⁻¹' A) =
      if x < i then ENNReal.ofReal (k (i-x)) else 0)
    (hNonneg : ∀ z : ℝ, 0 < z → 0 ≤ k z) :
    ((M.prod N) A).toReal = ∫ z in Ioi 0, k z ∂(M.map (fun i => i-x)) := by sorry
