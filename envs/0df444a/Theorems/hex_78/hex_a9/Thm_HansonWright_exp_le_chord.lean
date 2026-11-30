-- Prove2me | Theorems.hex_78.hex_a9.Thm_HansonWright_exp_le_chord
-- name    : HansonWright.exp_le_chord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:52.53615+00:00
-- url     : https://prove2.me/theorems/78a9aeb3-fe39-5d7f-b075-17b9b9d753e3
-- title:
--   Hanson Wright: exp le chord
-- statement:
--   Convexity of `exp` gives the chord bound on a compact interval.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L756-L790
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L756-L790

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

theorem HansonWright.exp_le_chord {R t x : ℝ} (hR : 0 < R) (hx : x ∈ Set.Icc (-R) R) :
    exp (t * x) ≤ ((R - x) / (2 * R)) * exp (t * (-R)) +
      ((x + R) / (2 * R)) * exp (t * R) := by sorry
