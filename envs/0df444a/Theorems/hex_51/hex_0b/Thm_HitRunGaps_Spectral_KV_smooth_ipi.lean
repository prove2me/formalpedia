-- Prove2me | Theorems.hex_51.hex_0b.Thm_HitRunGaps_Spectral_KV_smooth_ipi
-- name    : HitRunGaps.Spectral.KV.smooth_ipi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:58:16.305161+00:00
-- url     : https://prove2.me/theorems/510b9507-1f3b-5da9-9a24-af327cccaab4
-- title:
--   Improved Poincaré inequality with gauge weight for $C^1$ functions
-- statement:
--   Let $n\ge1$, $K\subset\mathbb R^n$ bounded, open and convex with $B(c,r)\subseteq K\subseteq\bar B(c,D)$, $r>0$, $C_{PI}(K)\le P$, $P\ge0$, and let $p(y)=\|y-c\|_{K-c}$ be the gauge of $K$ about $c$. For $0<\sigma\le1$ write $K_\sigma=\{p<\sigma\}=c+\sigma(K-c)$. For every $C^1$ function $g:\mathbb R^n\to\mathbb R$ there is $z\in\mathbb R$ with
--   $$\int_{K_\sigma}(g-z)^2\,dy\le(128D^2+32n^2P)\int_{K_\sigma}(\sigma-p(y))^2\,|\nabla g(y)|^2\,dy .$$
--
--   Since $\delta_K(y)\ge r(1-p(y))$, for $\sigma=1$ this is an improved Poincaré inequality $C_{IPI}\lesssim(D^2+n^2C_{PI})/r^2$ (Corollary 3.2). The proof compares $g$ with $g(c+\alpha(\cdot-c))$, $\alpha=1-\frac1{2n}$: the difference is controlled along rays by a weighted Hardy estimate, and the dilated function by the Poincaré inequality of $K$.
--
--   **Formalization Note** Throughout, $K\subset\mathbb R^n$ is the platform carrier `Space n` $=\mathbb R^n$ with Lebesgue measure; $L^2(K)$ means `Lp ℝ 2 (volume.restrict K)`, `poincare K` is the platform's least Poincaré constant over the domain Sobolev class $H^1(K)$, `covarianceNorm K` is $\|\mathrm{Cov}(\pi_K)\|_{op}$ for the uniform law $\pi_K$, and `CertBound`, `TestGradLimit`, `frob`, `tr`, `skew`, `gaugeAt` are from the definition file `HitRunGaps_Spectral_KV_Cert`.
-- source:
--   Kook–Vempala, Spectral Gaps of Hit-and-Run and Coordinate Hit-and-Run, STOC 2027 submission #207 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/207.pdf), Theorem 3.1 and its proof (pp. 9–10), in an $L^2$ (Hardy-weighted) form.

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory
open scoped Convolution
noncomputable section

namespace HitRunGaps.Spectral.KV

theorem smooth_ipi {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) {c : Space n} {r D P : ℝ}
    (hr : 0 < r) (hball : Metric.ball c r ⊆ K) (hD : K ⊆ Metric.closedBall c D)
    (hP0 : 0 ≤ P) (hP : poincare K ≤ ENNReal.ofReal P)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) :
    ∃ z : ℝ, ∫ y in {y | gaugeAt K c y < σ}, (g y - z) ^ 2 ≤
      (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) *
        ∫ y in {y | gaugeAt K c y < σ}, (σ - gaugeAt K c y) ^ 2 * ‖fderiv ℝ g y‖ ^ 2 := by sorry

end HitRunGaps.Spectral.KV
