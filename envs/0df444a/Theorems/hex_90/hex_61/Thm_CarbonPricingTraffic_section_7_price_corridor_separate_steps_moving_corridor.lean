-- Prove2me | Theorems.hex_90.hex_61.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_moving_corridor
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_moving_corridor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:12:20.974878+00:00
-- url     : https://prove2.me/theorems/90611352-2710-566c-8860-35e7932b3104
-- title:
--   Corridor pricing with a moving price corridor: ‖λ_{k+1} − λ*‖_w ≤ q ‖λ_k − λ*‖_w + D_k
-- statement:
--   **Trial-and-error pricing with a moving price corridor: one-step contraction and an explicit error bound in terms of how far the corridor bounds deviate from their target values.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Fix a target corridor $[\ell_j,h_j]$ with $0\le\ell_j$, and let $\lambda^*$ be a corridor equilibrium for it, with flow $x^*$: $\ell_j\le\lambda^*_j\le h_j$, $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$, and $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   The corridor actually applied in period $k$ is $[\ell_{k,j},h_{k,j}]$ with $0\le\ell_{k,j}\le h_{k,j}$; it may change over time, for example when a price ceiling is indexed or phased in. Starting from $\lambda^0\ge0$, the regulator runs
--   $$\lambda^{k+1}_j=\min\Bigl\{h_{k,j},\ \max\bigl\{\ell_{k,j},\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\},\qquad\alpha>0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$.
--
--   Let $q=\sqrt{1-\alpha\kappa}$ and let
--   $$D_k=\Bigl(\sum_j\frac{\max\{|\ell_{k,j}-\ell_j|,\ |h_{k,j}-h_j|\}^2}{w_j}\Bigr)^{1/2}$$
--   measure the deviation of the period-$k$ corridor from the target corridor. Then:
--
--   1. (one-step contraction) for every $k$, $\|\lambda^{k+1}-\lambda^*\|_w\le q\,\|\lambda^k-\lambda^*\|_w+D_k$;
--   2. (error bound) for every $n$,
--   $$\|\lambda^n-\lambda^*\|_w\le q^n\,\|\lambda^0-\lambda^*\|_w+\sum_{i=0}^{n-1}q^{\,n-1-i}D_i .$$
--
--   If $\kappa>0$ and the corridor is eventually fixed at its target, the bound shows linear convergence from then on; deviations of the corridor in the past are forgotten geometrically.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Weighted norms are written as `Real.sqrt` of weighted sums of squares.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Section 1, p. 3 (ETS-II for road transport); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Corridor pricing with period-k bounds [lo_k, hi_k] (0 ≤ lo_k ≤ hi_k) around a corridor equilibrium λ* of a target corridor [lo, hi], under the hypotheses of the weighted corridor linear rate, with q = √(1 − α κ) and D_k = √(Σ_j max(|lo_kj − lo_j|, |hi_kj − hi_j|)² / w_j): ‖λ_{k+1} − λ*‖_w ≤ q ‖λ_k − λ*‖_w + D_k, and ‖λ_n − λ*‖_w ≤ q^n ‖λ_0 − λ*‖_w + Σ_{i<n} q^(n−1−i) D_i. -/
theorem section_7_price_corridor_separate_steps_moving_corridor (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (lok hik : ℕ → J → ℝ) (hlok : ∀ k j, 0 ≤ lok k j) (hlohik : ∀ k j, lok k j ≤ hik k j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hik k j) (max (lok k j)
      (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    (∀ k, Real.sqrt (∑ j, (lam (k + 1) j - ls j) ^ 2 / w j) ≤
        Real.sqrt (1 - α * κ) * Real.sqrt (∑ j, (lam k j - ls j) ^ 2 / w j) +
          Real.sqrt (∑ j, max |lok k j - lo j| |hik k j - hi j| ^ 2 / w j)) ∧
    ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        ∑ i ∈ Finset.range n, Real.sqrt (1 - α * κ) ^ (n - 1 - i) *
          Real.sqrt (∑ j, max |lok i j - lo j| |hik i j - hi j| ^ 2 / w j) := by sorry

end CarbonPricingTraffic
