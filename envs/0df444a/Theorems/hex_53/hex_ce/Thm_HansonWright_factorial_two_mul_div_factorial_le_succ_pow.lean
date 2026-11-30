-- Prove2me | Theorems.hex_53.hex_ce.Thm_HansonWright_factorial_two_mul_div_factorial_le_succ_pow
-- name    : HansonWright.factorial_two_mul_div_factorial_le_succ_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:37:53.081142+00:00
-- url     : https://prove2.me/theorems/53ce8a81-01c3-53aa-aad2-82b6e36ec681
-- title:
--   Hanson Wright: factorial two mul div factorial le succ pow
-- statement:
--   A factorial estimate used to sum the square-exponential moment series.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L995-L1005
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L995-L1005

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

theorem HansonWright.factorial_two_mul_div_factorial_le_succ_pow (m : ℕ) :
    (Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ) ≤
      ((2 * m + 1 : ℕ) : ℝ) ^ m := by sorry
