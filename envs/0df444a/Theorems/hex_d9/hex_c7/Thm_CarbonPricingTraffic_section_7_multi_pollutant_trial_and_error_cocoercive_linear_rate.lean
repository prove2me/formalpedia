-- Prove2me | Theorems.hex_d9.hex_c7.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_cocoercive_linear_rate
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_cocoercive_linear_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:29:33.61153+00:00
-- url     : https://prove2.me/theorems/d9c751a8-ae20-5b0b-a220-d53b854014ca
-- title:
--   Multi-pollutant trial-and-error pricing: linear rate under $\alpha C \le \mu$
-- statement:
--   This result gives a linear (geometric) convergence rate for multi-pollutant trial-and-error pricing under a step-size condition that does not involve the response modulus $\kappa$.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Assume the emission response is strongly monotone in prices with modulus $\kappa$: for every $\lambda\ge0$,
--   $$\sum_j(\lambda_j-\lambda^*_j)\bigl(G_j(x(\lambda))-G_j(x^*)\bigr)\ \le\ -\kappa\,\|\lambda-\lambda^*\|^2 .$$
--   Run the projected update with a constant step $\alpha>0$,
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\},$$
--   where $\alpha\kappa\le1$ and $\alpha C\le\mu$. Then, for every $n$,
--   $$\|\lambda^n-\lambda^*\|^2\ \le\ (1-\alpha\kappa)^n\,\|\lambda^0-\lambda^*\|^2 .$$
--
--   The earlier multi-pollutant linear rate needs $\alpha C^2\le\kappa\mu^2$. Since the response condition at any $\lambda\ne\lambda^*$ forces $\kappa\le C/\mu$, that condition implies $\alpha C\le\mu$, so this version allows larger steps. The admissible step size $\mu/C$ depends only on the network and the emission factors, not on the response modulus $\kappa$, which is usually unknown to the regulator.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The condition $\alpha\kappa\le1$ is stated explicitly.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Multi-pollutant trial-and-error pricing converges linearly, `‖λⁿ - λ*‖² ≤ (1 - ακ)ⁿ ‖λ⁰ - λ*‖²`, under the step condition `α C ≤ μ` (co-coercive version). -/
theorem section_7_multi_pollutant_trial_and_error_cocoercive_linear_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n, ∑ j, (lam n j - ls j) ^ 2 ≤ (1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 := by sorry

end CarbonPricingTraffic
