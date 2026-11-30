-- Prove2me | Theorems.hex_81.hex_09.Thm_HansonWright_abs_mul_le_inv_two_of_abs_le
-- name    : HansonWright.abs_mul_le_inv_two_of_abs_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:42:05.145129+00:00
-- url     : https://prove2.me/theorems/8109ded0-121e-5c16-b2fc-274287d105c6
-- title:
--   Hanson Wright: abs mul le inv two of abs le
-- statement:
--   The Hanson Wright construction uses the abs mul le inv two of abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3934-L3942
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3934-L3942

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

theorem HansonWright.abs_mul_le_inv_two_of_abs_le {a C l : ℝ}
    (ha : 0 < a) (hC : 0 < C)
    (hl : |l| ≤ (2 * C * a)⁻¹) :
    |l| * a ≤ 1 / (2 * C) := by sorry
