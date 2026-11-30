-- Prove2me | Theorems.hex_61.hex_b1.Thm_HitRunGaps_Spectral_KV_smooth_weighted_ibp
-- name    : HitRunGaps.Spectral.KV.smooth_weighted_ibp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:57:37.493584+00:00
-- url     : https://prove2.me/theorems/61b1bf69-2eac-52a4-850f-09122601e3f6
-- title:
--   Weighted estimate $\|W\nabla h\|_2\le 2\Lambda\|G\|$ for smooth $\nabla h=\operatorname{div}G$ (Lemma B.5, smooth case)
-- statement:
--   Let $h\in C^2(\mathbb R^n)$ and let $G=(G_{ij})$ be $C^1$ functions with $G_{ij}=-G_{ji}$. Let $a\in C^1(\mathbb R^n)$ with $|\nabla a|\le\Lambda$ everywhere and $\{a\ge0\}$ compact, and suppose $\partial_ih=\sum_j\partial_jG_{ij}$ at every point where $a>0$. Then, with $W=\max(a,0)$,
--   $$\int_{\mathbb R^n}W^2|\nabla h|^2\,dx\le4\Lambda^2\int_{\{a>0\}}\sum_{i<j}G_{ij}^2\,dx .$$
--
--   This is the computation in the proof of Lemma B.5 with the weight $\delta$ replaced by the compactly supported weight $W$: integration by parts, the vanishing of $\langle\nabla^2h,G\rangle$ (symmetric against antisymmetric), and the Lagrange identity $\sum_{i<j}(u_jv_i-u_iv_j)^2\le|u|^2|v|^2$.
--
--   **Formalization Note** Throughout, $K\subset\mathbb R^n$ is the platform carrier `Space n` $=\mathbb R^n$ with Lebesgue measure; $L^2(K)$ means `Lp ℝ 2 (volume.restrict K)`, `poincare K` is the platform's least Poincaré constant over the domain Sobolev class $H^1(K)$, `covarianceNorm K` is $\|\mathrm{Cov}(\pi_K)\|_{op}$ for the uniform law $\pi_K$, and `CertBound`, `TestGradLimit`, `frob`, `tr`, `skew`, `gaugeAt` are from the definition file `HitRunGaps_Spectral_KV_Cert`.
-- source:
--   Kook–Vempala, Spectral Gaps of Hit-and-Run and Coordinate Hit-and-Run, STOC 2027 submission #207 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/207.pdf), Lemma B.5 and its proof (p. 15).

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory
open scoped Convolution
noncomputable section

namespace HitRunGaps.Spectral.KV

theorem smooth_weighted_ibp {n : ℕ} (h : Space n → ℝ) (G : Fin n → Fin n → Space n → ℝ)
    (hh : ContDiff ℝ 2 h) (hGs : ∀ i j, ContDiff ℝ 1 (G i j)) (hG : ∀ i j, G i j = -G j i)
    (a : Space n → ℝ) (ha : ContDiff ℝ 1 a) {Λ : ℝ} (hΛ : ∀ x, ‖fderiv ℝ a x‖ ≤ Λ)
    (hcpt : IsCompact {x | 0 ≤ a x})
    (heq : ∀ x, 0 < a x → ∀ i, HunterPDE.Shared.partialDeriv h i x =
      ∑ j, HunterPDE.Shared.partialDeriv (G i j) j x) :
    ∫ x, (max (a x) 0) ^ 2 * ‖fderiv ℝ h x‖ ^ 2 ≤
      4 * Λ ^ 2 * ∫ x in {x | 0 < a x}, ∑ i, ∑ j, if i < j then (G i j x) ^ 2 else 0 := by sorry

end HitRunGaps.Spectral.KV
