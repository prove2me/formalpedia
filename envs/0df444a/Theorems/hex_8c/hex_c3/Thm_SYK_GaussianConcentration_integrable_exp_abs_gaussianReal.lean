-- Prove2me | Theorems.hex_8c.hex_c3.Thm_SYK_GaussianConcentration_integrable_exp_abs_gaussianReal
-- name    : SYK.GaussianConcentration.integrable_exp_abs_gaussianReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:57:00.250083+00:00
-- url     : https://prove2.me/theorems/8cc3aa97-71b9-51b4-b873-3bf2132c203e
-- title:
--   Gaussian Concentration: integrable exp abs gaussian Real
-- statement:
--   `exp (c |y|)` is integrable against the one-dimensional standard Gaussian.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/StandardGaussian.lean#L247-L258
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/StandardGaussian.lean#L247-L258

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

theorem SYK.GaussianConcentration.integrable_exp_abs_gaussianReal (c : ℝ) :
    Integrable (fun y : ℝ => Real.exp (c * |y|)) (gaussianReal 0 1) := by sorry
