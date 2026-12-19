-- Prove2me | Theorems.hex_b5.hex_62.Thm_CarbonPricingTraffic_section_7_price_corridor_stopping_time_bound
-- name    : CarbonPricingTraffic.section_7_price_corridor_stopping_time_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:13:55.12443+00:00
-- url     : https://prove2.me/theorems/b5626342-b0af-5db4-b3a5-7fbc7568cb0c
-- title:
--   Corridor pricing: the stopping rule fires within a logarithmic number of steps
-- statement:
--   **Corridor pricing: an explicit bound on when the stopping rule fires.**
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\ell_j,h_j]$ with $\ell_j\ge0$. Write $C=\sum_j\|g_j\|^2$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell_j\le\lambda^*_j\le h_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\ell_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<h_j$ then $G_j(x^*)\le B_j$.
--
--   Assume $\kappa>0$ and, for all $\lambda\ge0$,
--   $$\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|^2 .$$
--   Assume also $\alpha>0$, $\alpha\kappa\le1$ and $\alpha C^2\le\kappa\mu^2$. Run the clamped update
--   $$\lambda^{k+1}_j=\min\bigl\{h_j,\ \max\{\ell_j,\ \lambda^k_j+\alpha(G_j(x(\lambda^k))-B_j)\}\bigr\}$$
--   from $\lambda^0\ge0$. Let $q=\sqrt{1-\alpha\kappa}$ and $D_0=\|\lambda^0-\lambda^*\|^2$. For every $\varepsilon>0$ and every $n$ with
--   $$\alpha\kappa\,n\ \ge\ \log\frac{4D_0}{(1-q)^2\varepsilon^2},$$
--   we have
--
--   1. $\|\lambda^n-\lambda^{n+1}\|\le(1-q)\varepsilon$, so the corridor stopping rule has fired by iteration $n$; and
--   2. $\|\lambda^n-\lambda^*\|\le\varepsilon$.
--
--   So in an emission trading system with a price corridor, the update-size stopping rule fires within a logarithmic number of iterations, and at that point the price is $\varepsilon$-accurate.
--
--   **Formalization Note** Norms are Euclidean, written as square roots of sums of squares. Lean's `Real.log` returns $0$ at $0$, so the case $D_0=0$ is included.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Stopping-time bound for corridor pricing: under the hypotheses of the corridor linear rate with `κ > 0`, `q = √(1 − α κ)` and `D_0 = ‖λ_0 − λ*‖²`, for every `ε > 0` and every `n` with `log(4 D_0 / ((1 − q)² ε²)) ≤ α κ n`, we have `‖λ_n − λ_{n+1}‖ ≤ (1 − q) ε` (the stopping rule has fired) and `‖λ_n − λ*‖ ≤ ε`. -/
theorem section_7_price_corridor_stopping_time_bound (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ ε > 0, ∀ n : ℕ,
      Real.log (4 * (∑ j, (lam 0 j - ls j) ^ 2) / ((1 - Real.sqrt (1 - α * κ)) ^ 2 * ε ^ 2)) ≤
          α * κ * n →
        Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2) ≤ (1 - Real.sqrt (1 - α * κ)) * ε ∧
        Real.sqrt (∑ j, (lam n j - ls j) ^ 2) ≤ ε := by sorry

end CarbonPricingTraffic
