-- Prove2me | Theorems.hex_d8.hex_85.Thm_UniformKIV_hHat_measurable
-- name    : UniformKIV.hHat_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:54:08.188736+00:00
-- url     : https://prove2.me/theorems/d885a54f-6edd-53ef-80c5-3e29ab6f17bb
-- title:
--   The KIV estimator is a measurable function of the sample
-- statement:
--   Let $\psi:\mathcal X\to H_x$ and $\phi:\mathcal Z\to H_z$ be measurable feature maps into separable real Hilbert spaces, and let $\mu,\lambda>0$. Then the KIV estimator
--
--   $$\hat h(D)=\hat T_{\mu,\lambda}^{-1}\hat S^*(\hat S_z+\mu)^{-1}E_n[Y\phi(Z)]$$
--
--   is a measurable function of the sample $D=(Z_i,X_i,Y_i)_{i\le n}$.
--
--   This is the implicit measurability behind every probability statement about $\hat h$ in the paper, for example the coverage probabilities of Theorem 1. The estimator is a continuous function of the finitely many feature vectors $\psi(X_i),\phi(Z_i)$ and outcomes $Y_i$, since operator inversion is continuous on invertible operators.
-- source:
--   Lob, Singh and Vijaykumar, arXiv:2511.21603v3, https://arxiv.org/abs/2511.21603, the KIV estimator of Section 2 and Algorithm 1 (pp. 6-7); measurability is implicit in Definitions 1-2 (p. 9) and Theorem 1 (p. 16).

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator

open scoped InnerProductSpace
open MeasureTheory UniformKIV

theorem UniformKIV.hHat_measurable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (hψ : Measurable M.ψ) (hϕ : Measurable M.ϕ) (n : ℕ)
    (μ lam : ℝ) (hμ : 0 < μ) (hlam : 0 < lam) :
    Measurable (fun D : Fin n → 𝒵 × 𝒳 × ℝ => hHat M n D μ lam) := by sorry
