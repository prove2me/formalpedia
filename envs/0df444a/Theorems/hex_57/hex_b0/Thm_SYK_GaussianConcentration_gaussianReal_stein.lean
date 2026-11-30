-- Prove2me | Theorems.hex_57.hex_b0.Thm_SYK_GaussianConcentration_gaussianReal_stein
-- name    : SYK.GaussianConcentration.gaussianReal_stein
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:58:41.526585+00:00
-- url     : https://prove2.me/theorems/57b086c4-8f80-5e5b-8368-5ec523a929fd
-- title:
--   Gaussian Concentration: gaussian Real stein
-- statement:
--   **One-dimensional Gaussian integration by parts (Stein's identity).**  For a `C¹`
--   function `g` on `ℝ` whose value and derivative grow no faster than `C e^{c|x|}`, integration
--   against the standard Gaussian satisfies `∫ x * g x dγ = ∫ g' x dγ`.  This follows from the
--   boundary-free integration-by-parts on `ℝ` together with the identity `φ' = -x φ` for the
--   Gaussian density `φ`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/StandardGaussian.lean#L290-L339
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/StandardGaussian.lean#L290-L339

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

theorem SYK.GaussianConcentration.gaussianReal_stein (g g' : ℝ → ℝ)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg'cont : Continuous g')
    (C c : ℝ) (hgbound : ∀ x, |g x| ≤ C * Real.exp (c * |x|))
    (hg'bound : ∀ x, |g' x| ≤ C * Real.exp (c * |x|)) :
    ∫ x, x * g x ∂(gaussianReal 0 1) = ∫ x, g' x ∂(gaussianReal 0 1) := by sorry
