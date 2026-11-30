-- Prove2me | Theorems.hex_cb.hex_40.Thm_HansonWright_hanson_wright_inequality_hdp_explicit
-- name    : HansonWright.hanson_wright_inequality_hdp_explicit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:42:15.336979+00:00
-- url     : https://prove2.me/theorems/cb40a800-4141-56d1-9e3f-408517780541
-- title:
--   Hanson Wright: hanson wright inequality hdp explicit
-- statement:
--   Hanson-Wright inequality in the HDP normalization.
--
--   The scale `K` is the maximum coordinate ψ₂ scale.  The proof expands this
--   definition into the exact MGF bounds required by `hanson_wright_inequality`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L4449-L4476
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L4449-L4476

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

theorem HansonWright.hanson_wright_inequality_hdp_explicit {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {X : Fin n → Ω → ℝ}
    {K C t : ℝ} (hK_def : K = maxSubGaussianPsi2Norm X μ) (hK : 0 < K)
    (hC : 0 < C) (hC_domain : 4 * exp 1 ≤ C)
    (hC_diag_quad : 8 * exp 1 ^ 3 ≤ C)
    (hC_offdiag_domain : 16 * exp 1 ≤ C ^ 2)
    (hC_offdiag_quad : 64 * exp 1 ^ 2 ≤ C)
    (hF : 0 < frobeniusNorm A) (hOp : 0 < operatorNorm A)
    (h_indep : iIndepFun X μ)
    (hX_center : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_finite : ∀ i, HasFiniteSubGaussianPsi2Norm (X i) μ)
    (ht : 0 ≤ t) :
    (μ {ω | t ≤ |centeredQuadraticForm μ A X ω|}).toReal ≤
      2 * exp (-(1 / (4 * C)) *
        min (t ^ 2 / (K ^ 4 * frobeniusNorm A ^ 2))
          (t / (K ^ 2 * operatorNorm A))) := by sorry
