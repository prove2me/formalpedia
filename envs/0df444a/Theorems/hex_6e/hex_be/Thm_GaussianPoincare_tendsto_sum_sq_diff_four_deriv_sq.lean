-- Prove2me | Theorems.hex_6e.hex_be.Thm_GaussianPoincare_tendsto_sum_sq_diff_four_deriv_sq
-- name    : GaussianPoincare.tendsto_sum_sq_diff_four_deriv_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:45.234137+00:00
-- url     : https://prove2.me/theorems/6ebe7b98-5ad1-5025-bc4a-60899e5c9c57
-- title:
--   Gaussian Poincare: tendsto sum sq diff four deriv sq
-- statement:
--   **Main Intermediate Result (sum version)**:
--
--   For f ∈ C_c²(ℝ), as n → ∞:
--     ∑ᵢ E[(f(Sₙ + (1-εᵢ)/√n) - f(Sₙ - (1+εᵢ)/√n))²] → 4 · E[f'(X)²]
--
--   where X ~ N(0,1).
--
--   This follows from the n-times version by symmetry: all terms in the sum are equal.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L891-L943
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L891-L943

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound

theorem GaussianPoincare.tendsto_sum_sq_diff_four_deriv_sq {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Tendsto (fun n => ∑ i : Fin (n + 1), ∫ x,
        (f (aPlusProd (n + 1) i x) - f (aMinusProd (n + 1) i x))^2
          ∂rademacherProductMeasure (n + 1))
    atTop (𝓝 (4 * ∫ x, (deriv f x)^2 ∂stdGaussianMeasure)) := by sorry
