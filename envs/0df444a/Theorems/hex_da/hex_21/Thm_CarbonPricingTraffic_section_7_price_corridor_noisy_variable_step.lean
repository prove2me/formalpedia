-- Prove2me | Theorems.hex_da.hex_21.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_variable_step
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_variable_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:33:36.962983+00:00
-- url     : https://prove2.me/theorems/da21a163-12f0-58f6-a1b7-d0cba125f133
-- title:
--   Noisy variable-step corridor pricing: price error bounded by the weighted accumulated noise
-- statement:
--   This result shows that trial-and-error pricing inside a price corridor stays stable when emissions are observed with errors and the step size changes from round to round. Price corridors are the price floors and ceilings of an emission trading system such as ETS-II. The price error grows by at most the step-weighted accumulated observation error.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$. Each pollutant has a price corridor $[\ell_j,h_j]$ with $\ell_j\ge0$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell_j\le\lambda^*_j\le h_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\ell_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<h_j$ then $G_j(x^*)\le B_j$.
--
--   In round $k$ the regulator observes emission levels $o^k\in\mathbb R^J$, which may differ from the true levels $G(x(\lambda^k))$. Write
--   $$\nu_k=\|o^k-G(x(\lambda^k))\|$$
--   for the observation error. Start from any $\lambda^0\ge0$, choose steps $\alpha_k>0$ with $\alpha_kC\le2\mu$, and update
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha_k(o^k_j-B_j)\bigr\}\Bigr\}.$$
--   Then, for every $n$,
--   $$\|\lambda^n-\lambda^*\|\ \le\ \|\lambda^0-\lambda^*\|+\sum_{k<n}\alpha_k\,\nu_k .$$
--
--   So measurement errors can only add to the distance from a corridor equilibrium, step-weighted. Without errors, the distance does not increase.
--
--   **Formalization Note.** Norms are Euclidean, written as square roots of sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Noisy corridor-clamped trial-and-error pricing with variable steps `α_k C ≤ 2μ`: `‖λₙ − λ*‖ ≤ ‖λ₀ − λ*‖ + Σ_{k<n} α_k ν_k` for any corridor equilibrium `λ*`, where `ν_k` is the observation error in round `k`. -/
theorem section_7_price_corridor_noisy_variable_step (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (hαC : ∀ k, α k * ∑ j, ∑ ip, g j ip ^ 2 ≤ 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α k * (obs k j - B j)))) :
    ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2) ≤ Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) +
      ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) := by sorry

end CarbonPricingTraffic
