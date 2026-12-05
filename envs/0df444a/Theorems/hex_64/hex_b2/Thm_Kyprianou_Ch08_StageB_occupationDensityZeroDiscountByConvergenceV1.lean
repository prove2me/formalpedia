-- Prove2me | Theorems.hex_64.hex_b2.Thm_Kyprianou_Ch08_StageB_occupationDensityZeroDiscountByConvergenceV1
-- name    : Kyprianou.Ch08.StageB.occupationDensityZeroDiscountByConvergenceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:14:03.878823+00:00
-- url     : https://prove2.me/theorems/64b29530-8b0a-5b02-9a49-0e8e1c5b5c0f
-- title:
--   Zero-discount limit of a discounted occupation density
-- statement:
--   If every positive discount in the sequence 1/(n+1) gives equality between a discounted time integral and a spatial density integral, and the spatial densities converge under a finite bound, then the undiscounted time integral equals the limiting density integral.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.NNReal.Basic

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.occupationDensityZeroDiscountByConvergenceV1 {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] (ν : Measure ℝ≥0) (f : ℝ≥0 → ℝ≥0∞)
    (hf : AEMeasurable f ν) (G : ℕ → E → ℝ≥0∞) (g : E → ℝ≥0∞)
    (hG : ∀ n, AEMeasurable (G n) μ) (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hBd : ∀ n, G n ≤ᵐ[μ] fun _ => M)
    (hLim : ∀ᵐ z ∂μ, Tendsto (fun n => G n z) atTop (𝓝 (g z)))
    (hEq : ∀ n : ℕ, (∫⁻ t, ENNReal.ofReal
        (Real.exp (-(1 / ((n : ℝ) + 1)) * (t : ℝ))) * f t ∂ν) =
      ∫⁻ z, G n z ∂μ) :
    (∫⁻ t, f t ∂ν) = ∫⁻ z, g z ∂μ := by sorry
