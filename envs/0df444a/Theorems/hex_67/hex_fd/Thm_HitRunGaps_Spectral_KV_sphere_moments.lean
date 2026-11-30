-- Prove2me | Theorems.hex_67.hex_fd.Thm_HitRunGaps_Spectral_KV_sphere_moments
-- name    : HitRunGaps.Spectral.KV.sphere_moments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:57:59.928053+00:00
-- url     : https://prove2.me/theorems/67fdd1d4-50d8-46c8-948d-2a472768ad33
-- title:
--   Second and fourth moments of the uniform law on $S^{n-1}$
-- statement:
--   Let $n\ge1$ and let $\sigma$ be the normalized surface measure on the unit sphere $S^{n-1}\subset\mathbb R^n$ (`sphereUniform n`). Then $\sigma$ is a probability measure carried by unit vectors,
--   $$\int\theta_i\theta_j\,d\sigma(\theta)=\frac{\delta_{ij}}{n},$$
--   and for every real $n\times n$ matrix $M$,
--   $$\int(\theta^{\mathsf T}M\theta)^2\,d\sigma(\theta)\le\frac{(\operatorname{tr}M)^2+2\sum_{i,j}M_{ij}^2}{n(n+2)}.$$
--
--   These are (2.1) and the upper bound implied by (2.2), $\mathbb E[(\theta^{\mathsf T}M\theta)^2]=\frac{(\operatorname{tr}M)^2+2\|\operatorname{sym}M\|_F^2}{n(n+2)}$, which follow from $\mathbb E[\theta_i\theta_j\theta_k\theta_l]=\frac{\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk}}{n(n+2)}$.
--
--   **Formalization Note** Throughout, $K\subset\mathbb R^n$ is the platform carrier `Space n` $=\mathbb R^n$ with Lebesgue measure; $L^2(K)$ means `Lp ℝ 2 (volume.restrict K)`, `poincare K` is the platform's least Poincaré constant over the domain Sobolev class $H^1(K)$, `covarianceNorm K` is $\|\mathrm{Cov}(\pi_K)\|_{op}$ for the uniform law $\pi_K$, and `CertBound`, `TestGradLimit`, `frob`, `tr`, `skew`, `gaugeAt` are from the definition file `HitRunGaps_Spectral_KV_Cert`.
-- source:
--   Kook–Vempala, Spectral Gaps of Hit-and-Run and Coordinate Hit-and-Run, STOC 2027 submission #207 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/207.pdf), identities (2.1)–(2.2), p. 8.

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory
open scoped Convolution
noncomputable section

namespace HitRunGaps.Spectral.KV

theorem sphere_moments {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (SmithHitAndRun.RandomDir.sphereUniform n) ∧
    (∀ᵐ θ ∂SmithHitAndRun.RandomDir.sphereUniform n, ‖θ‖ = 1) ∧
    (∀ i j : Fin n, ∫ θ, θ i * θ j ∂SmithHitAndRun.RandomDir.sphereUniform n =
      if i = j then 1 / (n : ℝ) else 0) ∧
    (∀ M : Matrix (Fin n) (Fin n) ℝ,
      ∫ θ, (∑ i, ∑ j, M i j * θ i * θ j) ^ 2 ∂SmithHitAndRun.RandomDir.sphereUniform n ≤
        ((∑ i, M i i) ^ 2 + 2 * ∑ i, ∑ j, (M i j) ^ 2) / ((n : ℝ) * ((n : ℝ) + 2))) := by sorry

end HitRunGaps.Spectral.KV
