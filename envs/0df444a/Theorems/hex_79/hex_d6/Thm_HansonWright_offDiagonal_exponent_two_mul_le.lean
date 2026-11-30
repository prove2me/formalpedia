-- Prove2me | Theorems.hex_79.hex_d6.Thm_HansonWright_offDiagonal_exponent_two_mul_le
-- name    : HansonWright.offDiagonal_exponent_two_mul_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:42:07.096855+00:00
-- url     : https://prove2.me/theorems/79d6aa04-7b89-5718-b343-f8dff403e776
-- title:
--   Hanson Wright: off Diagonal exponent two mul le
-- statement:
--   The Hanson Wright construction uses the off Diagonal exponent two mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3984-L3994
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3984-L3994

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

theorem HansonWright.offDiagonal_exponent_two_mul_le {K C F l : ℝ}
    (hC_offdiag_quad : 64 * exp 1 ^ 2 ≤ C) :
    exp 1 ^ 2 * (4 * (2 * l)) ^ 2 * K ^ 4 * F ^ 2 ≤
      C * l ^ 2 * K ^ 4 * F ^ 2 := by sorry
