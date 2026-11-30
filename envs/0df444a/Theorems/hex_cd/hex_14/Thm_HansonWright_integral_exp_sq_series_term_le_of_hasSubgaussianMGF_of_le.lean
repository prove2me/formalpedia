-- Prove2me | Theorems.hex_cd.hex_14.Thm_HansonWright_integral_exp_sq_series_term_le_of_hasSubgaussianMGF_of_le
-- name    : HansonWright.integral_exp_sq_series_term_le_of_hasSubgaussianMGF_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:36:12.055015+00:00
-- url     : https://prove2.me/theorems/cd1489dd-9776-5176-9231-4e4dc80d4d57
-- title:
--   Hanson Wright: integral exp sq series term le of has Subgaussian MGF of le
-- statement:
--   A geometric Taylor-term bound using any positive real proxy above the sub-Gaussian parameter.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1104-L1197
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1104-L1197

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

theorem HansonWright.integral_exp_sq_series_term_le_of_hasSubgaussianMGF_of_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ} (hθ : 0 ≤ θ)
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0) (m : ℕ) :
    ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ
      ≤ exp 1 * (θ * C0 * exp 1) ^ m := by sorry
