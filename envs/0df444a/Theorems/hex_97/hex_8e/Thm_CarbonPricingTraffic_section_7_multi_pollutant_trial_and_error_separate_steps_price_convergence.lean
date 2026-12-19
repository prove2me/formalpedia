-- Prove2me | Theorems.hex_97.hex_8e.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_price_convergence
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_price_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:29:30.41395+00:00
-- url     : https://prove2.me/theorems/978e3b46-7985-568d-adf6-b8fceddf8030
-- title:
--   Multi-pollutant trial-and-error prices with separate step sizes converge to a market equilibrium
-- statement:
--   This result shows that when every credit market adjusts its own price by trial and error with its own step size, the price vector itself converges to a market equilibrium, not only the flows.
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Assume some feasible flow respects every budget. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$.
--
--   Starting from any $\lambda_0\ge0$, market $j$ updates with its own step size $\alpha_j>0$:
--   $$\lambda_{k+1,j}=\max\Big(0,\ \lambda_{k,j}+\alpha_j\big(G_j(x(\lambda_k))-B_j\big)\Big),$$
--   where
--   $$\sum_j\alpha_j\|g_j\|^2<2\mu .$$
--   Then there are a price vector $\bar\lambda\ge0$ and a flow $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$ such that:
--
--   1. $\bar x$ respects every budget, $G_j(\bar x)\le B_j$;
--   2. complementary slackness holds, $\bar\lambda_j\,(G_j(\bar x)-B_j)=0$ for all $j$, so $(\bar x,\bar\lambda)$ is a market equilibrium;
--   3. $\lambda_k\to\bar\lambda$;
--   4. $\|x(\lambda_k)-\bar x\|^2\to0$.
--
--   The common-step version is the special case $\alpha_j\equiv\alpha$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Multi-pollutant trial-and-error prices with separate step sizes converge to a market
equilibrium** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 7, p. 40: several pollutants and robust pricing rules; Section 5.3,
pp. 33–34, market equilibria of credit markets). Let `τ` be continuous and `μ`-strongly monotone on
the feasible set, `g_j` constant emission factors of `J` pollutants with budgets `B_j` such that some
feasible flow respects all budgets, and `xs l ∈ WE(τ + Σ_j l_j g_j)` for `l ≥ 0`. Each credit market
`j` updates `λ_{k+1,j} = max(0, λ_{k,j} + α_j (G_j(x(λ_k)) − B_j))` with its own step `α_j > 0`,
where `Σ_j α_j ‖g_j‖² < 2μ`. Then the price vectors converge to a market-equilibrium price vector
`λ̄` (nonnegative, with an equilibrium flow `x̄` respecting all budgets and complementary
slackness), and `‖x(λ_k) − x̄‖² → 0`. -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_price_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xb ip) ^ 2) Filter.atTop (nhds 0) := by sorry

end CarbonPricingTraffic
