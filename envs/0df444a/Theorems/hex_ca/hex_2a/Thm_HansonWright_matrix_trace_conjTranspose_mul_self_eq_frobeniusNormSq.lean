-- Prove2me | Theorems.hex_ca.hex_2a.Thm_HansonWright_matrix_trace_conjTranspose_mul_self_eq_frobeniusNormSq
-- name    : HansonWright.matrix_trace_conjTranspose_mul_self_eq_frobeniusNormSq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:59:29.228497+00:00
-- url     : https://prove2.me/theorems/ca2aab3d-559a-5755-a8f2-65700940afea
-- title:
--   Hanson Wright: matrix trace conj Transpose mul self eq frobenius Norm Sq
-- statement:
--   The Hanson Wright construction uses the matrix trace conj Transpose mul self eq frobenius Norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1555-L1566
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1555-L1566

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

theorem HansonWright.matrix_trace_conjTranspose_mul_self_eq_frobeniusNormSq {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.conjTranspose * A).trace = frobeniusNormSq A := by sorry
