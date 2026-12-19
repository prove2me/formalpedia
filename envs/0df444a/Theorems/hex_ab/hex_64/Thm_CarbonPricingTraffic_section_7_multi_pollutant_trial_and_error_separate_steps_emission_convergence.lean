-- Prove2me | Theorems.hex_ab.hex_64.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_emission_convergence
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_emission_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:55:55.394416+00:00
-- url     : https://prove2.me/theorems/ab642651-75f2-5fcf-b69f-d51e4249e728
-- title:
--   Multi-pollutant pricing with pollutant-specific steps: emissions converge, caps met, priced pollutants exhaust their budget
-- statement:
--   **Under multi-pollutant trial-and-error pricing with pollutant-specific step sizes, emissions converge, every cap is met asymptotically, and pollutants with a positive limit price exhaust their budget.**
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Assume some feasible flow respects every budget (a feasible budget in the sense of Definition 2.2). For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$.
--
--   Each pollutant has its own step size $\alpha_j>0$. From any $\lambda_0\ge0$, run
--   $$\lambda_{k+1,j}=\max\Big(0,\ \lambda_{k,j}+\alpha_j\big(G_j(x(\lambda_k))-B_j\big)\Big),\qquad\sum_j\alpha_j\|g_j\|^2<2\mu .$$
--   Then there is a market equilibrium $(\bar\lambda,\bar x)$, with $\bar\lambda\ge0$, $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$, $G_j(\bar x)\le B_j$ and $\bar\lambda_j(G_j(\bar x)-B_j)=0$, such that $\lambda_k\to\bar\lambda$ and:
--
--   1. emissions converge: $G_j(x(\lambda_k))\to G_j(\bar x)$ for every $j$;
--   2. **budget exhaustion for priced pollutants:** if $\bar\lambda_j>0$, then $G_j(x(\lambda_k))\to B_j$;
--   3. **asymptotic compliance:** for every $\varepsilon>0$, from some round on, $G_j(x(\lambda_k))\le B_j+\varepsilon$ for all $j$ simultaneously.
--
--   The pricing rule therefore does not over-abate in the limit. Any pollutant that ends up with a positive price uses its whole budget, so the cap is met without unnecessary reductions, as in a market equilibrium of tradable credits. A common step size is the special case $\alpha_j=\alpha$.
--
--   **Formalization Note** Equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`; budget feasibility is `Inst.Respects`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Definition 2.2, p. 9; Section 5.3, pp. 33-34 (market equilibria of tradable credit schemes); Section 7 (Conclusion), p. 40 (robust pricing rules; several pollutants)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under multi-pollutant trial-and-error pricing with per-pollutant steps α_j, Σ α_j ‖g_j‖² < 2μ, and a feasible budget, emissions converge to those of a market equilibrium; every cap is met asymptotically, and pollutants with positive limit price exhaust their budget. -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_emission_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (hfeas : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g) B y)
    (α : J → ℝ) (hα : ∀ j, 0 < α j) (hαC : ∑ j, α j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, 0 ≤ lb j) ∧ xb ∈ N.WE τ (Inst.constExt g) lb ∧
      N.Respects (Inst.constExt g) B xb ∧
      (∀ j, lb j * (Inst.totalExt (Inst.constExt g) j xb - B j) = 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, 0 < lb j → Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (B j))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, ∀ j,
        Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j + ε := by sorry

end CarbonPricingTraffic
