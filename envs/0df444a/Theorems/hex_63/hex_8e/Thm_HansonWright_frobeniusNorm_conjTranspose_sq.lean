-- Prove2me | Theorems.hex_63.hex_8e.Thm_HansonWright_frobeniusNorm_conjTranspose_sq
-- name    : HansonWright.frobeniusNorm_conjTranspose_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:00:31.371564+00:00
-- url     : https://prove2.me/theorems/638ee925-b49b-5c2b-a311-4a57f5bdc1a0
-- title:
--   Hanson Wright: frobenius Norm conj Transpose sq
-- statement:
--   The Hanson Wright construction uses the frobenius Norm conj Transpose sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1589-L1591
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1589-L1591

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

theorem HansonWright.frobeniusNorm_conjTranspose_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm A.conjTranspose ^ 2 = frobeniusNorm A ^ 2 := by sorry
