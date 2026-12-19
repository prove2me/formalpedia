-- Prove2me | Theorems.hex_9b.hex_75.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_stopping_rule
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_stopping_rule
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:34:51.587597+00:00
-- url     : https://prove2.me/theorems/9b75550e-bc81-54d9-ab43-f48e3570d95c
-- title:
--   Noisy corridor pricing: a correct and terminating stopping rule
-- statement:
--   **Noisy corridor pricing: a correct and terminating stopping rule.**
--
--   The setting is emission pricing inside a price corridor, as in an emission trading system with price floors and ceilings (ETS-II), when the regulator observes emissions only with bounded error.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$. Each pollutant has a price corridor $[\ell_j,h_j]$ with $\ell_j\ge0$. For each $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell_j\le\lambda^*_j\le h_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\ell_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<h_j$ then $G_j(x^*)\le B_j$.
--
--   Assume the emission response is strongly monotone with modulus $\kappa>0$: for every $\lambda\ge0$,
--   $$\sum_j(\lambda_j-\lambda^*_j)\bigl(G_j(x(\lambda))-G_j(x^*)\bigr)\le-\kappa\|\lambda-\lambda^*\|^2 .$$
--   Starting from $\lambda^0\ge0$, the regulator observes $o^k\in\mathbb R^J$ with $\|o^k-G(x(\lambda^k))\|\le V$ for every $k$, and updates
--   $$\lambda^{k+1}_j=\min\bigl\{h_j,\ \max\{\ell_j,\ \lambda^k_j+\alpha(o^k_j-B_j)\}\bigr\},$$
--   where $\alpha>0$, $\alpha\kappa\le1$ and $\alpha C^2\le\kappa\mu^2$. Let $q=\sqrt{1-\alpha\kappa}\in[0,1)$ and fix a threshold $\theta>2\alpha V/(1-q)$. Then:
--
--   1. **(correctness)** whenever $\|\lambda^n-\lambda^{n+1}\|\le\theta$, we have
--   $$(1-q)\|\lambda^n-\lambda^*\|\le\theta+\alpha V;$$
--   2. **(termination)** some $n$ satisfies $\|\lambda^n-\lambda^{n+1}\|\le\theta$.
--
--   So for corridor pricing with noisy emission data, the rule "stop at the first $n$ with $\|\lambda^n-\lambda^{n+1}\|\le\theta$" always terminates. When it stops, the price is within $(\theta+\alpha V)/(1-q)$ of the equilibrium price.
--
--   **Formalization Note** Norms are Euclidean, written as square roots of sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Stopping rule for noisy corridor pricing: under the hypotheses of the noisy corridor linear rate with `κ > 0` and `q = √(1 − α κ)`, for every threshold `θ > 2 α V / (1 − q)`, (1) `‖λ_n − λ_{n+1}‖ ≤ θ` implies `(1 − q) ‖λ_n − λ*‖ ≤ θ + α V`, and (2) some `n` satisfies `‖λ_n − λ_{n+1}‖ ≤ θ`. -/
theorem section_7_price_corridor_noisy_stopping_rule (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * (obs k j - B j))))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    ∀ θ > 2 * α * V / (1 - Real.sqrt (1 - α * κ)),
      (∀ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2) ≤ θ →
        (1 - Real.sqrt (1 - α * κ)) * Real.sqrt (∑ j, (lam n j - ls j) ^ 2) ≤ θ + α * V) ∧
      (∃ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2) ≤ θ) := by sorry

end CarbonPricingTraffic
