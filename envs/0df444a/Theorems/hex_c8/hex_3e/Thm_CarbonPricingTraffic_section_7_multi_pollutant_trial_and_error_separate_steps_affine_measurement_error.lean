-- Prove2me | Theorems.hex_c8.hex_3e.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_affine_measurement_error
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_affine_measurement_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:17:54.591482+00:00
-- url     : https://prove2.me/theorems/c83ea8f0-d894-5afc-a2ce-33551b957287
-- title:
--   Affine calibration error turns the cap into an effective cap (B_j - b_j) / c_j (multi-pollutant pricing)
-- statement:
--   **An affine calibration error (a misestimated emission factor plus a constant offset) turns the cap $B_j$ into the effective cap $(B_j-b_j)/c_j$.**
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$.
--
--   The regulator's measuring instrument is miscalibrated in an affine way: a gain $c_j>0$ and an offset $b_j\in\mathbb R$, so that
--   $$o_{k,j}=c_j\,G_j(x(\lambda_k))+b_j .$$
--   Each pollutant has its own step size $\alpha_j>0$, and from any $\lambda_0\ge0$ the regulator runs
--   $$\lambda_{k+1,j}=\max\big(0,\ \lambda_{k,j}+\alpha_j(o_{k,j}-B_j)\big),\qquad\sum_j\alpha_jc_j\|g_j\|^2<2\mu .$$
--   Assume the effective budget $\big((B_j-b_j)/c_j\big)_j$ is feasible. Then there is a market equilibrium $(\bar\lambda,\bar x)$ for the effective budget: $\bar\lambda\ge0$, $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$, $G_j(\bar x)\le(B_j-b_j)/c_j$, and $\bar\lambda_j\big(G_j(\bar x)-(B_j-b_j)/c_j\big)=0$. Moreover $\lambda_k\to\bar\lambda$ and:
--
--   1. the true emissions converge, $G_j(x(\lambda_k))\to G_j(\bar x)\le(B_j-b_j)/c_j$;
--   2. the measurements converge, $o_{k,j}\to c_jG_j(\bar x)+b_j\le B_j$;
--   3. if $\bar\lambda_j>0$, then $G_j(x(\lambda_k))\to(B_j-b_j)/c_j$ and $o_{k,j}\to B_j$.
--
--   This contains the additive bias ($c_j=1$) and the proportional error ($b_j=0$) as special cases. The measured emissions always behave as if the cap $B_j$ were enforced; the true emissions follow the effective cap $(B_j-b_j)/c_j$, which is the value the true emissions must take for the instrument to read $B_j$. The gain also multiplies the effective step size by $c_j$, which is why the stability condition reads $\sum_j\alpha_jc_j\|g_j\|^2<2\mu$.
--
--   **Formalization Note** Equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`; feasibility of the effective budget is `Inst.Respects` with budget `(B - b) / c`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (pricing rules robust to uncertain emission parameters; several pollutants); Section 6.1, p. 36 (edge length used as a proxy for emissions); Definition 2.2, p. 9 (feasible budgets); Section 5.3, p. 33 (market equilibria of tradable credit schemes)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- With measurements c_j G_j + b_j (gain c_j > 0, offset b_j), multi-pollutant trial-and-error pricing with steps α_j and Σ α_j c_j ‖g_j‖² < 2μ converges to a market equilibrium for the effective budget (B_j - b_j) / c_j; priced pollutants end at (B_j - b_j) / c_j in truth and at B_j in measurement. -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_affine_measurement_error (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (c : J → ℝ) (hc : ∀ j, 0 < c j) (b : J → ℝ)
    (hfeas : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g) (fun j => (B j - b j) / c j) y)
    (α : J → ℝ) (hα : ∀ j, 0 < α j) (hαC : ∑ j, α j * c j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hobs : ∀ k j, obs k j = c j * Inst.totalExt (Inst.constExt g) j (xs (lam k)) + b j)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α j * (obs k j - B j))) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, 0 ≤ lb j) ∧ xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, Inst.totalExt (Inst.constExt g) j xb ≤ (B j - b j) / c j) ∧
      (∀ j, lb j * (Inst.totalExt (Inst.constExt g) j xb - (B j - b j) / c j) = 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
        (nhds (c j * Inst.totalExt (Inst.constExt g) j xb + b j))) ∧
      (∀ j, 0 < lb j → Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds ((B j - b j) / c j))) ∧
      (∀ j, 0 < lb j → Filter.Tendsto (fun k => obs k j) Filter.atTop (nhds (B j))) := by sorry

end CarbonPricingTraffic
