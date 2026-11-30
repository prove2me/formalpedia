-- Prove2me | Theorems.hex_ba.hex_89.Thm_HansonWright_frobeniusNormSq_cutMatrix_le
-- name    : HansonWright.frobeniusNormSq_cutMatrix_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:15.665189+00:00
-- url     : https://prove2.me/theorems/ba891f80-c3bd-50be-8929-4066e65a5fd7
-- title:
--   Hanson Wright: frobenius Norm Sq cut Matrix le
-- statement:
--   The Hanson Wright construction uses the frobenius Norm Sq cut Matrix le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L375-L382
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L375-L382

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

theorem HansonWright.frobeniusNormSq_cutMatrix_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) :
    frobeniusNormSq (cutMatrix A s) ≤ frobeniusNormSq A := by sorry
