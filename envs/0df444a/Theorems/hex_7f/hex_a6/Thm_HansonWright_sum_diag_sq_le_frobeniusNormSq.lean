-- Prove2me | Theorems.hex_7f.hex_a6.Thm_HansonWright_sum_diag_sq_le_frobeniusNormSq
-- name    : HansonWright.sum_diag_sq_le_frobeniusNormSq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:38.332134+00:00
-- url     : https://prove2.me/theorems/7fa6e021-9f05-52d6-98b2-cd3f8c35d380
-- title:
--   Hanson Wright: sum diag sq le frobenius Norm Sq
-- statement:
--   The Hanson Wright construction uses the sum diag sq le frobenius Norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L648-L652
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L648-L652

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

theorem HansonWright.sum_diag_sq_le_frobeniusNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i, A i i ^ 2) ≤ frobeniusNormSq A := by sorry
