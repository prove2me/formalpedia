-- Prove2me | Theorems.hex_91.hex_f6.Thm_HansonWright_integral_exp_quadraticForm_cutMatrix_le
-- name    : HansonWright.integral_exp_quadraticForm_cutMatrix_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:41:54.332064+00:00
-- url     : https://prove2.me/theorems/91f6b2e8-bc6f-5b4c-80d1-a3f74620cc45
-- title:
--   Hanson Wright: integral exp quadratic Form cut Matrix le
-- statement:
--   The Hanson Wright construction uses the integral exp quadratic Form cut Matrix le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3722-L3744
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3722-L3744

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

theorem HansonWright.integral_exp_quadraticForm_cutMatrix_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) {X : Fin n → Ω → ℝ} {K l : ℝ}
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hsmall :
      (K ^ 2 * l ^ 2 / 2) * K ^ 2 * operatorNorm (cutMatrix A s) ^ 2 * exp 1 ≤ 1 / 2) :
    ∫ ω, exp (l * quadraticForm (cutMatrix A s) (fun i => X i ω)) ∂μ ≤
      exp (exp 1 ^ 2 * l ^ 2 * K ^ 4 * frobeniusNorm (cutMatrix A s) ^ 2) := by sorry
