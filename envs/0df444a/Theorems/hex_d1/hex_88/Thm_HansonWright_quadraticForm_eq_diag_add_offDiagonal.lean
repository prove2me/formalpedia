-- Prove2me | Theorems.hex_d1.hex_88.Thm_HansonWright_quadraticForm_eq_diag_add_offDiagonal
-- name    : HansonWright.quadraticForm_eq_diag_add_offDiagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:41:29.088164+00:00
-- url     : https://prove2.me/theorems/d1882298-5a0b-5eeb-b07b-cc9036e37c39
-- title:
--   Hanson Wright: quadratic Form eq diag add off Diagonal
-- statement:
--   The Hanson Wright construction uses the quadratic Form eq diag add off Diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2843-L2882
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2843-L2882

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

theorem HansonWright.quadraticForm_eq_diag_add_offDiagonal {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadraticForm A x =
      (∑ i, A i i * x i ^ 2) + quadraticForm (offDiagonalMatrix A) x := by sorry
