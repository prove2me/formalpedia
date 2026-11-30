-- Prove2me | Theorems.hex_97.hex_7a.Thm_HansonWright_centeredQuadraticForm_eq_diagonal_add_offDiagonal
-- name    : HansonWright.centeredQuadraticForm_eq_diagonal_add_offDiagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:41:35.402171+00:00
-- url     : https://prove2.me/theorems/977a9e3d-0e7e-5892-afd0-9d512cf1a9e2
-- title:
--   Hanson Wright: centered Quadratic Form eq diagonal add off Diagonal
-- statement:
--   The Hanson Wright construction uses the centered Quadratic Form eq diagonal add off Diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2977-L3043
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2977-L3043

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

theorem HansonWright.centeredQuadraticForm_eq_diagonal_add_offDiagonal {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {X : Fin n → Ω → ℝ} {K : ℝ}
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ) :
    centeredQuadraticForm μ A X =
      fun ω => diagonalCenteredQuadraticForm μ A X ω +
        quadraticForm (offDiagonalMatrix A) (fun i => X i ω) := by sorry
