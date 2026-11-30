-- Prove2me | Theorems.hex_a7.hex_d5.Thm_SYK_GaussianConcentration_integrable_exp_mul_norm
-- name    : SYK.GaussianConcentration.integrable_exp_mul_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:56:40.933493+00:00
-- url     : https://prove2.me/theorems/a7d52e21-1a14-5d02-8d28-3c0baebed157
-- title:
--   Gaussian Concentration: integrable exp mul norm
-- statement:
--   Exponential-of-norm functions are integrable against the standard Euclidean Gaussian.
--   By Fernique's theorem, `exp (C ‖x‖²)` is integrable for some `C > 0`, and completing the
--   square gives `c ‖x‖ ≤ C ‖x‖² + c² / (4C)`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/StandardGaussian.lean#L78-L92
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/StandardGaussian.lean#L78-L92

module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ENNReal NNReal
open MeasureTheory
open ProbabilityTheory
open SYK SYK.GaussianConcentration

theorem SYK.GaussianConcentration.integrable_exp_mul_norm {ι : Type*} [Fintype ι] (c : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι => Real.exp (c * ‖x‖))
      (standardGaussianMeasureOnEuclidean ι) := by sorry
