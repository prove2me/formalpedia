-- Prove2me | Theorems.hex_7f.hex_a1.Thm_Kyprianou_Ch05_bivariateCrossingAmbientMeasurableV1
-- name    : Kyprianou.Ch05.bivariateCrossingAmbientMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:55:57.290047+00:00
-- url     : https://prove2.me/theorems/7fa169c9-7f7d-465d-a683-2bb71d1755d8
-- title:
--   bivariateCrossingAmbientMeasurableV1
-- statement:
--   The discounted marked crossing indicator is jointly measurable in the sample, real time, and bivariate jump mark when both pre-jump coordinate versions are jointly measurable.
-- source:
--   Kyprianou (2006), Chapter 5, Exercise 5.4.

import Theorems.hex_74.hex_d1.Thm_Kyprianou_Ch05_bivariateCrossingKernelMeasurableV1
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateCrossingAmbientMeasurableV1
    {Λ : Type} [MeasurableSpace Λ] (V W : NNReal → Λ → ℝ)
    (hV : Measurable (Function.uncurry V)) (hW : Measurable (Function.uncurry W))
    (η x : ℝ) (T S B A : Set ℝ)
    (hT : MeasurableSet T) (hS : MeasurableSet S) (hB : MeasurableSet B) (hA : MeasurableSet A) :
    Measurable (fun p : Λ × (ℝ × (ℝ × ℝ)) =>
      if 0 < p.2.1 ∧ p.2.2.1 ∈ T ∧ V p.2.1.toNNReal p.1 ∈ S ∧
        x-W p.2.1.toNNReal p.1 ∈ B ∧ W p.2.1.toNNReal p.1+p.2.2.2-x ∈ A ∧
        W p.2.1.toNNReal p.1 ≤ x ∧ x < W p.2.1.toNNReal p.1+p.2.2.2
      then ENNReal.ofReal (Real.exp (-η*p.2.1)) else 0) := by sorry
