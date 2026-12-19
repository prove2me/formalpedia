-- Prove2me | Theorems.hex_bc.hex_73.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_separate_steps_measurement_bias
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_measurement_bias
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:12:05.256011+00:00
-- url     : https://prove2.me/theorems/bc7396b1-b5a8-5a9f-a614-f84fa3582aec
-- title:
--   Bias plus summable noise: multi-pollutant pricing with pollutant-specific steps shifts the outcome by exactly the bias
-- statement:
--   **Bias plus summable noise: with pollutant-specific steps, a systematic measurement bias still shifts the outcome by exactly the bias, and vanishing random errors do not change this.**
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$.
--
--   The regulator's measurements $o_{k,j}$ carry a constant systematic bias $b_j\in\mathbb R$ plus random errors: the residual errors, measured in the weighted norm,
--   $$\nu_k=\Big(\sum_jw_j\big(o_{k,j}-b_j-G_j(x(\lambda_k))\big)^2\Big)^{1/2},$$
--   are summable. With weights $w_j>0$ and a base step $\alpha>0$, from any $\lambda_0\ge0$ the regulator runs
--   $$\lambda_{k+1,j}=\max\big(0,\ \lambda_{k,j}+\alpha w_j(o_{k,j}-B_j)\big),\qquad\alpha\sum_jw_j\|g_j\|^2<2\mu .$$
--   Assume the shifted budget $B-b$ is feasible, i.e. some feasible flow $y$ has $G_j(y)\le B_j-b_j$ for all $j$. Then there is a market equilibrium $(\bar\lambda,\bar x)$ for the shifted budget, with $\bar\lambda\ge0$, $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$, $G_j(\bar x)\le B_j-b_j$ and $\bar\lambda_j\big(G_j(\bar x)-(B_j-b_j)\big)=0$, such that:
--
--   1. the true emissions converge, $G_j(x(\lambda_k))\to G_j(\bar x)\le B_j-b_j$;
--   2. the measurements converge, $o_{k,j}\to G_j(\bar x)+b_j\le B_j$;
--   3. for every $\varepsilon>0$, from some round on, $G_j(x(\lambda_k))\le B_j-b_j+\varepsilon$ and $o_{k,j}\le B_j+\varepsilon$ for all $j$.
--
--   So the measured emissions always appear compliant in the limit. The true emissions, however, settle at $B_j-b_j$. A regulator who overestimates emissions ($b_j>0$) forces an unnecessary reduction of $b_j$. One who underestimates them ($b_j<0$) lets true emissions exceed the cap by $|b_j|$. Summable random errors average out, but the systematic part passes one-for-one into the outcome. With $b=0$ this is noisy compliance, and with no random errors it is the bias-only result.
--
--   **Formalization Note** Equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`; feasibility of the shifted budget is `Inst.Respects` with budget `B - b`. Summability is Mathlib's `Summable` for the real sequence $\nu_k$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (pricing rules robust to uncertain emission parameters; several pollutants); Section 6.1, p. 36 (edge length used as a proxy for emissions); Definition 2.2, p. 9 (feasible budgets); Section 5.3, p. 33 (market equilibria of tradable credit schemes)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- With measurements carrying a constant bias b_j plus summable weighted errors, multi-pollutant trial-and-error pricing with steps α w_j reaches a market equilibrium for the shifted budget B − b: true emissions comply with B − b asymptotically, measurements with B. -/
theorem section_7_multi_pollutant_trial_and_error_noisy_separate_steps_measurement_bias (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (b : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (hfeas : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g) (fun j => B j - b j) y)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, w j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * w j * (obs k j - B j)))
    (hnoise : Summable fun k =>
      Real.sqrt (∑ j, w j * (obs k j - b j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, 0 ≤ lb j) ∧ xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, Inst.totalExt (Inst.constExt g) j xb ≤ B j - b j) ∧
      (∀ j, lb j * (Inst.totalExt (Inst.constExt g) j xb - (B j - b j)) = 0) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
        (nhds (Inst.totalExt (Inst.constExt g) j xb + b j))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, ∀ j,
        Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j - b j + ε ∧ obs k j ≤ B j + ε := by sorry

end CarbonPricingTraffic
