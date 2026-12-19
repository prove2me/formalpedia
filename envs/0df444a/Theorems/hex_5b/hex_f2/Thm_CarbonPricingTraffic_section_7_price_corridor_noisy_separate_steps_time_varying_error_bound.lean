-- Prove2me | Theorems.hex_5b.hex_f2.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_time_varying_error_bound
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_time_varying_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:42:18.036151+00:00
-- url     : https://prove2.me/theorems/5bf2a0c1-8451-5591-b2d1-77b302ef698e
-- title:
--   Noisy corridor pricing with time-varying errors: one-step contraction and the bound q^n‖λ_0 − λ*‖ + α Σ q^(n−1−i) e_i
-- statement:
--   **Noisy corridor pricing with time-varying measurement errors: a one-step contraction and the resulting explicit price-error bound.**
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
--   1. (one-step contraction) for every $k$,
--   $$\|\lambda^{k+1}-\lambda^*\|_w\le q\,\|\lambda^k-\lambda^*\|_w+\alpha\,e_k ;$$
--   2. (price-error bound) for every $n$,
--   $$\|\lambda^n-\lambda^*\|_w\le q^n\,\|\lambda^0-\lambda^*\|_w+\alpha\sum_{i=0}^{n-1}q^{\,n-1-i}\,e_i .$$
--
--   The bound weights each error by how long ago it occurred: old errors are damped geometrically. With a uniform bound $e_k\le V$ it gives the familiar estimate $q^n\|\lambda^0-\lambda^*\|_w+\alpha V\sum_{i<n}q^i$. It is sharper when the errors change over time; for example, errors that decay geometrically give a linear rate, and errors from a single bad period are forgotten at rate $q$.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Weighted norms are written as `Real.sqrt` of weighted sums of squares.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under the hypotheses of the weighted corridor linear rate (step α w_j clamped to [lo j, hi j]), with q = √(1 − α κ) and weighted errors e_k: ‖λ_{k+1} − λ*‖_w ≤ q ‖λ_k − λ*‖_w + α e_k, and hence ‖λ_n − λ*‖_w ≤ q^n ‖λ_0 − λ*‖_w + α Σ_{i<n} q^(n−1−i) e_i. -/
theorem section_7_price_corridor_noisy_separate_steps_time_varying_error_bound (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (∀ k, Real.sqrt (∑ j, (lam (k + 1) j - ls j) ^ 2 / w j) ≤
        Real.sqrt (1 - α * κ) * Real.sqrt (∑ j, (lam k j - ls j) ^ 2 / w j) +
          α * Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) ∧
    ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        α * ∑ i ∈ Finset.range n, Real.sqrt (1 - α * κ) ^ (n - 1 - i) *
          Real.sqrt (∑ j, w j * (obs i j - Inst.totalExt (Inst.constExt g) j (xs (lam i))) ^ 2) := by sorry

end CarbonPricingTraffic
