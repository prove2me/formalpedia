-- Prove2me | Theorems.hex_d3.hex_9e.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_variable_step_price_convergence
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_variable_step_price_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:04:45.506259+00:00
-- url     : https://prove2.me/theorems/d39e9a7e-202e-5627-b604-c905fe5a71a2
-- title:
--   Variable-step multi-pollutant pricing converges to a market equilibrium
-- statement:
--   This result shows that multi-pollutant trial-and-error pricing with variable step sizes always finds a market equilibrium whenever the budget is feasible. Both prices and flows converge, and no equilibrium needs to be known in advance.
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$. Assume the budget is feasible: some feasible flow $y$ satisfies $G_j(y)\le B_j$ for all $j$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Choose steps $\alpha_k>0$ with $\alpha_kC\le\mu$ for all $k$ and $\sum_k\alpha_k=\infty$. Start from any $\lambda^0\ge0$ and run the projected update
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha_k\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}.$$
--   Then there are a price vector $\bar\lambda$ and a flow $\bar x$ such that:
--
--   1. $\bar\lambda\ge0$ and $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$;
--   2. $G_j(\bar x)\le B_j$ for all $j$;
--   3. $\bar\lambda_j\,(G_j(\bar x)-B_j)=0$ for all $j$;
--   4. $\lambda^k\to\bar\lambda$ and $x(\lambda^k)\to\bar x$.
--
--   Conditions 1–3 say that $(\bar\lambda,\bar x)$ is a market equilibrium of the emission-credit market. The result extends the [constant-step price-convergence theorem](p2m:theorem/ba64e63e-cd08-5839-ad9f-5c4c3f4cb5ec) to step sizes that may vary from round to round, for example $\alpha_k=\alpha_0/(k+1)$.
--
--   **Formalization Note.** Budget feasibility is `∃ y ∈ N.feasible, N.Respects (Inst.constExt g) B y`. Divergence of $\sum_k\alpha_k$ is `¬ Summable α`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Multi-pollutant projected trial-and-error pricing with variable steps `α_k C ≤ μ`, `Σ α_k = ∞`, continuous strongly monotone costs and a feasible budget: prices converge to a market-equilibrium price and flows to its equilibrium flow. -/
theorem section_7_multi_pollutant_trial_and_error_variable_step_price_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (hfeas : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g) B y)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, α k * ∑ j, ∑ ip, g j ip ^ 2 ≤ μ)
    (hdiv : ¬ Summable α)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, 0 ≤ lb j) ∧ xb ∈ N.WE τ (Inst.constExt g) lb ∧
      N.Respects (Inst.constExt g) B xb ∧
      (∀ j, lb j * (Inst.totalExt (Inst.constExt g) j xb - B j) = 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xb ip) ^ 2) Filter.atTop (nhds 0) := by sorry

end CarbonPricingTraffic
