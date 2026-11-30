-- Prove2me | Theorems.hex_69.hex_0b.Thm_HansonWright_abs_quadraticForm_le
-- name    : HansonWright.abs_quadraticForm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:43.705314+00:00
-- url     : https://prove2.me/theorems/690b68ef-55e6-54a9-8a42-4522e3eb70f5
-- title:
--   Hanson Wright: abs quadratic Form le
-- statement:
--   The Hanson Wright construction uses the abs quadratic Form le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L680-L708
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L680-L708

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

theorem HansonWright.abs_quadraticForm_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {x : Fin n → ℝ} {K : ℝ} (hK : 0 ≤ K) (hx : ∀ i, |x i| ≤ K) :
    |quadraticForm A x| ≤ K ^ 2 * entrywiseL1Norm A := by sorry
