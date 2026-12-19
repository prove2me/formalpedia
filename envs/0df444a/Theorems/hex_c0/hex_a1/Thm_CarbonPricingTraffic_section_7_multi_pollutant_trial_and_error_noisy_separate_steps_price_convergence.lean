-- Prove2me | Theorems.hex_c0.hex_a1.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_separate_steps_price_convergence
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_price_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:36:49.417958+00:00
-- url     : https://prove2.me/theorems/c0a1e3ba-a76c-5e20-9d66-e74c8b0a6f36
-- title:
--   Noisy multi-pollutant trial-and-error pricing with pollutant-specific steps converges to a market equilibrium
-- statement:
--   **Noisy multi-pollutant trial-and-error pricing with pollutant-specific step sizes converges to a market equilibrium.**
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Assume some feasible flow respects every budget. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$.
--
--   Fix weights $w_j>0$ and a base step $\alpha>0$. Instead of the true emissions $G_j(x(\lambda_k))$, the regulator observes measurements $o_{k,j}$ and updates each price with its own step $\alpha w_j$, starting from any $\lambda_0\ge0$:
--   $$\lambda_{k+1,j}=\max\big(0,\ \lambda_{k,j}+\alpha w_j(o_{k,j}-B_j)\big),\qquad \alpha\sum_jw_j\|g_j\|^2<2\mu .$$
--   Assume the measurement errors, measured in the weighted norm
--   $$\nu_k=\Big(\sum_jw_j\big(o_{k,j}-G_j(x(\lambda_k))\big)^2\Big)^{1/2},$$
--   satisfy $\sum_k\nu_k<\infty$. Then there are a price vector $\bar\lambda\ge0$ and a flow $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$ such that:
--
--   1. $\bar x$ respects every budget, $G_j(\bar x)\le B_j$;
--   2. complementary slackness holds, $\bar\lambda_j\,(G_j(\bar x)-B_j)=0$ for all $j$, so $(\bar x,\bar\lambda)$ is a market equilibrium;
--   3. $\lambda_k\to\bar\lambda$;
--   4. $\|x(\lambda_k)-\bar x\|^2\to0$.
--
--   Each pollutant's regulator can therefore choose its own step size while measuring its emissions inexactly. With $w\equiv1$ this is the common-step noisy price-convergence result.
--
--   **Formalization Note** Equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Summability is Mathlib's `Summable` for the real sequence $\nu_k$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; pricing rules robust to uncertain parameters); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Noisy multi-pollutant trial-and-error pricing with pollutant-specific step sizes α w_j and summable weighted measurement errors converges to a market-equilibrium price vector, and the flows converge to its equilibrium flow. -/
theorem section_7_multi_pollutant_trial_and_error_noisy_separate_steps_price_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (hfeas : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g) B y)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, w j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * w j * (obs k j - B j)))
    (hnoise : Summable fun k =>
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, 0 ≤ lb j) ∧ xb ∈ N.WE τ (Inst.constExt g) lb ∧
      N.Respects (Inst.constExt g) B xb ∧
      (∀ j, lb j * (Inst.totalExt (Inst.constExt g) j xb - B j) = 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xb ip) ^ 2) Filter.atTop (nhds 0) := by sorry

end CarbonPricingTraffic
