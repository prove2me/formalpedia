-- Prove2me | Theorems.hex_d1.hex_75.Thm_SYK_GaussianConcentration_gaussian_cov_repr
-- name    : SYK.GaussianConcentration.gaussian_cov_repr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:05:10.085049+00:00
-- url     : https://prove2.me/theorems/d17587a4-2f46-53a2-9669-1d3e9f67bb4d
-- title:
--   Gaussian Concentration: gaussian cov repr
-- statement:
--   The covariance interpolation representation: `Cov = ∫₀^{π/2} sin θ · H θ dθ` where
--   `H θ = ∫∫ ⟪∇G x, ∇F (cos θ • x - sin θ • y)⟫`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/Smooth.lean#L778-L866
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/Smooth.lean#L778-L866

module
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Probability.Distributions.Fernique
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Definitions.hex_c2.hex_a6.Def_SYK_Probability_GaussianConcentration_Smooth
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open intervalIntegral
open SYK SYK.GaussianConcentration
variable {ι : Type*} [Fintype ι]

theorem SYK.GaussianConcentration.gaussian_cov_repr (F : EuclideanSpace ℝ ι → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hF : ContDiff ℝ 1 F) (hgrad : ∀ x, ‖gradient F x‖ ≤ L) (s : ℝ) :
    (∫ x, F x * Real.exp (s * F x) ∂(standardGaussianMeasureOnEuclidean ι))
        - (∫ x, F x ∂(standardGaussianMeasureOnEuclidean ι))
          * (∫ x, Real.exp (s * F x) ∂(standardGaussianMeasureOnEuclidean ι))
      = ∫ θ in (0:ℝ)..(Real.pi/2), Real.sin θ *
          ∫ x, ∫ y, inner ℝ (gradient (fun z => Real.exp (s * F z)) x)
            (gradient F (Real.cos θ • x - Real.sin θ • y))
            ∂(standardGaussianMeasureOnEuclidean ι) ∂(standardGaussianMeasureOnEuclidean ι) := by sorry
