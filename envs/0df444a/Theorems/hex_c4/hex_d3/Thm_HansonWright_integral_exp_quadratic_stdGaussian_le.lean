-- Prove2me | Theorems.hex_c4.hex_d3.Thm_HansonWright_integral_exp_quadratic_stdGaussian_le
-- name    : HansonWright.integral_exp_quadratic_stdGaussian_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:37:57.936127+00:00
-- url     : https://prove2.me/theorems/c4d32397-4827-5ff4-a271-8b2191577d4a
-- title:
--   Hanson Wright: integral exp quadratic std Gaussian le
-- statement:
--   Gaussian square-form bound for a positive symmetric operator, proved by spectral
--   diagonalization and one-dimensional square-exponential estimates.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1463-L1553
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1463-L1553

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

theorem HansonWright.integral_exp_quadratic_stdGaussian_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (T : E →L[ℝ] E) (hTpos : T.toLinearMap.IsPositive) {θ : ℝ} (hθ : 0 ≤ θ)
    (hsmall : ∀ i : Fin (Module.finrank ℝ E),
      θ * hTpos.isSymmetric.eigenvalues rfl i * exp 1 ≤ 1 / 2) :
    ∫ x : E, exp (θ * inner ℝ (T x) x) ∂(stdGaussian E) ≤
      exp (2 * exp 1 ^ 2 * θ *
        (∑ i : Fin (Module.finrank ℝ E), hTpos.isSymmetric.eigenvalues rfl i)) := by sorry
