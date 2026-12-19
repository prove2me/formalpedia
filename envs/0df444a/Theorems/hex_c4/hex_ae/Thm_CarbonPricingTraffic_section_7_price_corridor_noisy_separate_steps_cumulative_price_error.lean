-- Prove2me | Theorems.hex_c4.hex_ae.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_cumulative_price_error
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_cumulative_price_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:48:20.214691+00:00
-- url     : https://prove2.me/theorems/c4ae734c-dec0-5215-b7c5-d45c86f367dd
-- title:
--   Cumulative price error of noisy corridor pricing: (1 − q) Σ ‖λ_n − λ*‖ ≤ ‖λ_0 − λ*‖ + α Σ e_k
-- statement:
--   **Cumulative price error of noisy corridor pricing: the total price error is bounded by the initial error plus the total measurement error, and summable errors give summable price errors.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Each price is confined to a corridor $[\ell_j,h_j]$ with $0\le\ell_j$. Let $\lambda^*$ be a corridor equilibrium with flow $x^*$: $\ell_j\le\lambda^*_j\le h_j$, $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$, and $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   Starting from $\lambda^0\ge0$, the regulator observes noisy emissions $o^k$ and updates
--   $$\lambda^{k+1}_j=\min\bigl\{h_j,\ \max\{\ell_j,\ \lambda^k_j+\alpha w_j(o^k_j-B_j)\}\bigr\},\qquad\alpha>0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$.
--
--   Let $q=\sqrt{1-\alpha\kappa}$ and let
--   $$e_k=\Bigl(\sum_jw_j\bigl(o^k_j-G_j(x(\lambda^k))\bigr)^2\Bigr)^{1/2}$$
--   be the weighted observation error in period $k$. Then:
--
--   1. (cumulative bound) for every $N$,
--   $$(1-q)\sum_{n=0}^{N-1}\|\lambda^n-\lambda^*\|_w\le\|\lambda^0-\lambda^*\|_w+\alpha\sum_{k=0}^{N-1}e_k ;$$
--   2. (summability) if $\kappa>0$ and $\sum_ke_k<\infty$, then $\sum_n\|\lambda^n-\lambda^*\|_w<\infty$.
--
--   When $\kappa>0$ the factor $1-q$ is positive. The bound then controls the total price error over the whole run, which matters when the regulator cares about the accumulated deviation of the prices from their equilibrium values. In particular, summable measurement errors give price errors that are not only convergent but summable.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Weighted norms are written as `Real.sqrt` of weighted sums of squares.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under the hypotheses of the weighted corridor linear rate, with q = √(1 − α κ) and weighted errors e_k: (1 − q) Σ_{n<N} ‖λ_n − λ*‖_w ≤ ‖λ_0 − λ*‖_w + α Σ_{k<N} e_k for every N; if κ > 0 and the errors are summable, the price errors are summable. -/
theorem section_7_price_corridor_noisy_separate_steps_cumulative_price_error (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * w j * (obs k j - B j)))) :
    (∀ N : ℕ, (1 - Real.sqrt (1 - α * κ)) * ∑ n ∈ Finset.range N, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        α * ∑ k ∈ Finset.range N, Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) ∧
    (0 < κ → Summable (fun k => Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) →
      Summable (fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j))) := by sorry

end CarbonPricingTraffic
