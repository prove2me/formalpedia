-- Prove2me | Theorems.hex_5b.hex_f9.Thm_HansonWright_exp_mul_sq_eq_tsum
-- name    : HansonWright.exp_mul_sq_eq_tsum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:37:52.870228+00:00
-- url     : https://prove2.me/theorems/5bf9e03b-208c-5419-b4f6-22ca877bb146
-- title:
--   Hanson Wright: exp mul sq eq tsum
-- statement:
--   Pointwise power-series expansion of `exp (θ x²)`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L986-L992
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L986-L992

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

theorem HansonWright.exp_mul_sq_eq_tsum (θ x : ℝ) :
    exp (θ * x ^ 2) =
      ∑' m : ℕ, θ ^ m * x ^ (2 * m) / (Nat.factorial m : ℝ) := by sorry
