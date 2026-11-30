-- Prove2me | Theorems.hex_74.hex_51.Thm_HansonWright_integrable_exp_mul_sq_of_hasSubgaussianMGF
-- name    : HansonWright.integrable_exp_mul_sq_of_hasSubgaussianMGF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:00:47.84561+00:00
-- url     : https://prove2.me/theorems/74517d16-4589-5085-84fd-8a5f247aac66
-- title:
--   Hanson Wright: integrable exp mul sq of has Subgaussian MGF
-- statement:
--   Square-exponential integrability for a sub-Gaussian variable at small positive parameter.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1988-L1994
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1988-L1994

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

theorem HansonWright.integrable_exp_mul_sq_of_hasSubgaussianMGF {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθ_small : θ * ((c : ℝ) + 1) * exp 1 < 1) :
    Integrable (fun ω => exp (θ * X ω ^ 2)) μ := by sorry
