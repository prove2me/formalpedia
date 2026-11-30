-- Prove2me | Theorems.hex_5b.hex_47.Thm_HansonWright_integral_exp_mul_sq_le_one_add_tail_of_hasSubgaussianMGF_of_le
-- name    : HansonWright.integral_exp_mul_sq_le_one_add_tail_of_hasSubgaussianMGF_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:40:14.993257+00:00
-- url     : https://prove2.me/theorems/5b476565-ec21-53d4-9b44-798e27e55cef
-- title:
--   Hanson Wright: integral exp mul sq le one add tail of has Subgaussian MGF of le
-- statement:
--   A sharper square-exponential bound with the exact zeroth Taylor term isolated.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1316-L1364
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1316-L1364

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

theorem HansonWright.integral_exp_mul_sq_le_one_add_tail_of_hasSubgaussianMGF_of_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ} (hθ : 0 ≤ θ)
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0)
    (hθ_small : θ * C0 * exp 1 < 1) :
    ∫ ω, exp (θ * X ω ^ 2) ∂μ ≤
      1 + exp 1 * ((θ * C0 * exp 1) * (1 - θ * C0 * exp 1)⁻¹) := by sorry
