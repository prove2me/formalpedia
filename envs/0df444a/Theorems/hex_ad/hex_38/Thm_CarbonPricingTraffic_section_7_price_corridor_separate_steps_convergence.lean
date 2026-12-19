-- Prove2me | Theorems.hex_ad.hex_38.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_convergence
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:25:20.60135+00:00
-- url     : https://prove2.me/theorems/ad38301a-10e8-54a5-ab58-6b45f5e406ef
-- title:
--   Per-pollutant-step corridor pricing converges to a corridor equilibrium
-- statement:
--   This result shows that trial-and-error pricing with price floors and ceilings and per-pollutant step sizes always finds a corridor equilibrium. No equilibrium needs to be known in advance.
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, arbitrary budgets $B_j$, and price corridors $[\ell_j,h_j]$ with $0\le\ell_j\le h_j$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Fix per-pollutant steps $\alpha_j>0$ with
--   $$\sum_j\alpha_j\|g_j\|^2<2\mu .$$
--   Start from any $\lambda^0\ge0$ and run the clamped update
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}.$$
--   Then there are a price vector $\bar\lambda$ and a flow $\bar x$ such that:
--
--   1. $\ell\le\bar\lambda\le h$ and $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$;
--   2. $G_j(\bar x)\ge B_j$ whenever $\bar\lambda_j>\ell_j$;
--   3. $G_j(\bar x)\le B_j$ whenever $\bar\lambda_j<h_j$;
--   4. $\lambda^k\to\bar\lambda$ and $x(\lambda^k)\to\bar x$.
--
--   Conditions 1–3 say that $(\bar\lambda,\bar x)$ is a corridor equilibrium. The prices therefore converge to a corridor-equilibrium price, and the traffic converges to the corridor-equilibrium flow.
--
--   **Formalization Note.** Flow convergence is stated as $\|x(\lambda^k)-\bar x\|^2\to0$. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Clamped (price-corridor) trial-and-error pricing with per-pollutant steps, `Σ α_j‖g_j‖² < 2μ`, continuous strongly monotone costs, any budgets: prices converge to a corridor-equilibrium price and flows to its equilibrium flow. -/
theorem section_7_price_corridor_separate_steps_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (hlohi : ∀ j, lo j ≤ hi j)
    (α : J → ℝ) (hα : ∀ j, 0 < α j) (hαC : ∑ j, α j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, lo j ≤ lb j ∧ lb j ≤ hi j) ∧
      xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lo j < lb j → B j ≤ Inst.totalExt (Inst.constExt g) j xb) ∧
      (∀ j, lb j < hi j → Inst.totalExt (Inst.constExt g) j xb ≤ B j) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xb ip) ^ 2) Filter.atTop (nhds 0) := by sorry

end CarbonPricingTraffic
