-- Prove2me | Theorems.hex_b2.hex_c0.Thm_SYK_GaussianConcentration_integrable_abs_coord_mul_exp_c_sum_abs_pi
-- name    : SYK.GaussianConcentration.integrable_abs_coord_mul_exp_c_sum_abs_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:57:34.939614+00:00
-- url     : https://prove2.me/theorems/b2c0b3d0-3f4c-56de-9d3d-4424dedb6deb
-- title:
--   Gaussian Concentration: integrable abs coord mul exp c sum abs pi
-- statement:
--   `|yᵢ| exp (c ∑ⱼ |yⱼ|)` is integrable against the product standard Gaussian.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/StandardGaussian.lean#L363-L383
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/StandardGaussian.lean#L363-L383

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

theorem SYK.GaussianConcentration.integrable_abs_coord_mul_exp_c_sum_abs_pi {ι : Type*} [Fintype ι]
    (c : ℝ) (i : ι) :
    Integrable (fun y : ι → ℝ => |y i| * Real.exp (c * ∑ j, |y j|))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by sorry
