-- Prove2me | Theorems.hex_74.hex_f8.Thm_HansonWright_measurable_subtypeMask
-- name    : HansonWright.measurable_subtypeMask
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:37:29.158139+00:00
-- url     : https://prove2.me/theorems/74f8a0f5-6bcc-5660-b0ec-52adda0056f3
-- title:
--   Hanson Wright: measurable subtype Mask
-- statement:
--   The Hanson Wright construction uses the measurable subtype Mask property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L239-L246
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L239-L246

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

theorem HansonWright.measurable_subtypeMask {n : ℕ} (s : Finset (Fin n)) :
    Measurable (subtypeMask (n := n) s) := by sorry
