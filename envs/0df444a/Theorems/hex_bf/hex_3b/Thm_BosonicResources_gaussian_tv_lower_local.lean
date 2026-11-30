-- Prove2me | Theorems.hex_bf.hex_3b.Thm_BosonicResources_gaussian_tv_lower_local
-- name    : BosonicResources.gaussian_tv_lower_local
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-11-27T18:21:17.628092+00:00
-- url     : https://prove2.me/theorems/bf3b02ba-4d20-574f-b289-b6602106b0d9
-- title:
--   Local lower bound for total variation of nondegenerate Gaussians
-- statement:
--   For two nonsingular real Gaussian distributions P and Q with total variation distance at most 1/600, the maximum of the relative Frobenius covariance error and relative Euclidean mean error is at most 200 times their total variation distance. The errors are normalized by the covariance of Q.
-- source:
--   Chen et al., What resources are needed for optimal learning of bosonic Gaussian states?, arXiv:2603.18136, Appendix A.2, Lemma A.3, lower inequality, citing Arbas–Ashtiani–Liaw, Theorem 1.8. https://arxiv.org/html/2603.18136v2

import Mathlib
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist
open MeasureTheory ProbabilityTheory
open MarkovChainCLT (tvDist)
open scoped ENNReal Matrix

namespace BosonicResources

theorem gaussian_tv_lower_local {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ)
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hsmall : tvDist (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) ≤ 1 / 600) :
    1 / 200 * max (Real.sqrt (S₂⁻¹ * (S₁ - S₂) * S₂⁻¹ * (S₁ - S₂)).trace)
        (Real.sqrt ((WithLp.ofLp μ₂ - WithLp.ofLp μ₁) ⬝ᵥ (S₂⁻¹ *ᵥ (WithLp.ofLp μ₂ - WithLp.ofLp μ₁)))) ≤
        tvDist (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) := by sorry

end BosonicResources
