-- Prove2me | Theorems.hex_9b.hex_8d.Thm_CarbonPricingTraffic_section_7_price_corridor_variable_step_price_convergence
-- name    : CarbonPricingTraffic.section_7_price_corridor_variable_step_price_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:03:13.625634+00:00
-- url     : https://prove2.me/theorems/9b8d86f4-cd8a-5f29-9185-468ffac075b1
-- title:
--   Variable-step corridor pricing converges to a corridor equilibrium
-- statement:
--   This result shows that trial-and-error pricing with price floors and ceilings and variable step sizes always finds a corridor equilibrium. Both prices and flows converge, and no equilibrium needs to be known in advance.
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, arbitrary budgets $B_j$, and price corridors $[\ell_j,h_j]$ with $0\le\ell_j\le h_j$. Write $C=\sum_j\|g_j\|^2$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Choose steps $\alpha_k>0$ with $\alpha_kC\le\mu$ for all $k$ and $\sum_k\alpha_k=\infty$. Start from any $\lambda^0\ge0$ and run the clamped update
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha_k\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}.$$
--   Then there are a price vector $\bar\lambda$ and a flow $\bar x$ such that:
--
--   1. $\ell\le\bar\lambda\le h$ and $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$;
--   2. $G_j(\bar x)\ge B_j$ whenever $\bar\lambda_j>\ell_j$;
--   3. $G_j(\bar x)\le B_j$ whenever $\bar\lambda_j<h_j$;
--   4. $\lambda^k\to\bar\lambda$ and $x(\lambda^k)\to\bar x$.
--
--   Diminishing steps such as $\alpha_k=\alpha_0/(k+1)$ are therefore admissible. This extends the [constant-step convergence result for corridors](p2m:theorem/05abfb35-66c8-50bf-9f37-0a767edffb82) to variable steps.
--
--   **Formalization Note.** Divergence of $\sum_k\alpha_k$ is `¬ Summable α`, and flow convergence is stated for the squared error. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Clamped (price-corridor) trial-and-error pricing with variable steps `α_k C ≤ μ`, `Σ α_k = ∞`, continuous strongly monotone costs and any budgets: prices converge to a corridor-equilibrium price and flows to its equilibrium flow. -/
theorem section_7_price_corridor_variable_step_price_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (hlohi : ∀ j, lo j ≤ hi j)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, α k * ∑ j, ∑ ip, g j ip ^ 2 ≤ μ)
    (hdiv : ¬ Summable α)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, lo j ≤ lb j ∧ lb j ≤ hi j) ∧
      xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lo j < lb j → B j ≤ Inst.totalExt (Inst.constExt g) j xb) ∧
      (∀ j, lb j < hi j → Inst.totalExt (Inst.constExt g) j xb ≤ B j) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xb ip) ^ 2) Filter.atTop (nhds 0) := by sorry

end CarbonPricingTraffic
