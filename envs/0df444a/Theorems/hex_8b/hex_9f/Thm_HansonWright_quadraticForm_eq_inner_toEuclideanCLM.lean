-- Prove2me | Theorems.hex_8b.hex_9f.Thm_HansonWright_quadraticForm_eq_inner_toEuclideanCLM
-- name    : HansonWright.quadraticForm_eq_inner_toEuclideanCLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:37:44.001219+00:00
-- url     : https://prove2.me/theorems/8b9f662b-c28e-5a51-b7bf-5ba806ea58dc
-- title:
--   Hanson Wright: quadratic Form eq inner to Euclidean CLM
-- statement:
--   The Hanson Wright construction uses the quadratic Form eq inner to Euclidean CLM property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L634-L646
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L634-L646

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

theorem HansonWright.quadraticForm_eq_inner_toEuclideanCLM {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadraticForm A x =
      inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 x)) (WithLp.toLp 2 x) := by sorry
