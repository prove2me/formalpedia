-- Prove2me | Theorems.hex_d8.hex_d8.Thm_HansonWright_offDiagonal_small_two_mul_of_abs_le
-- name    : HansonWright.offDiagonal_small_two_mul_of_abs_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:42:06.095155+00:00
-- url     : https://prove2.me/theorems/d8d8f7f2-b30e-5adb-adc2-901ec2f7ad66
-- title:
--   Hanson Wright: off Diagonal small two mul of abs le
-- statement:
--   The Hanson Wright construction uses the off Diagonal small two mul of abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3944-L3982
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3944-L3982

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

theorem HansonWright.offDiagonal_small_two_mul_of_abs_le {K C op l : ℝ}
    (hK : 0 < K) (hC : 0 < C) (hop : 0 < op)
    (hC_sq : 16 * exp 1 ≤ C ^ 2)
    (hl : |l| ≤ (2 * C * K ^ 2 * op)⁻¹) :
    (K ^ 2 * (4 * (2 * l)) ^ 2 / 2) * K ^ 2 * op ^ 2 * exp 1 ≤ 1 / 2 := by sorry
