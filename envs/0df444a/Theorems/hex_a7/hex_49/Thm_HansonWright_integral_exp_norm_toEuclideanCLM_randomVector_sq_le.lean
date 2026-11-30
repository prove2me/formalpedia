-- Prove2me | Theorems.hex_a7.hex_49.Thm_HansonWright_integral_exp_norm_toEuclideanCLM_randomVector_sq_le
-- name    : HansonWright.integral_exp_norm_toEuclideanCLM_randomVector_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:41:48.307348+00:00
-- url     : https://prove2.me/theorems/a749029b-bb08-5bc5-9e97-759b92790bd1
-- title:
--   Hanson Wright: integral exp norm to Euclidean CLM random Vector sq le
-- statement:
--   Gaussian-comparison square-exponential bound for a linear image of an independent
--   sub-Gaussian vector.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3123-L3293
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3123-L3293

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]

theorem HansonWright.integral_exp_norm_toEuclideanCLM_randomVector_sq_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {X : Fin n → Ω → ℝ} {K θ : ℝ} (hθ : 0 ≤ θ)
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hsmall : θ * K ^ 2 * operatorNorm A ^ 2 * exp 1 ≤ 1 / 2) :
    ∫ ω, exp (θ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (randomVector X ω)‖ ^ 2) ∂μ ≤
      exp (2 * exp 1 ^ 2 * θ * K ^ 2 * frobeniusNorm A ^ 2) := by sorry
