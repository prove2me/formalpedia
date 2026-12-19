-- Prove2me | Theorems.hex_9e.hex_da.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_measurement_bias
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_measurement_bias
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:12:19.980374+00:00
-- url     : https://prove2.me/theorems/9edae920-497b-5a0c-906a-14d7e19c14ee
-- title:
--   Bias plus summable noise: corridor pricing with pollutant-specific steps shifts the effective cap by exactly the bias
-- statement:
--   **Bias plus summable noise in corridor pricing with pollutant-specific steps: the effective cap is shifted by exactly the bias.**
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $0\le\ell_j\le h_j$. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$.
--
--   The regulator's measurements $o_{k,j}$ carry a constant systematic bias $b_j\in\mathbb R$ plus random errors whose weighted size $\nu_k=\big(\sum_jw_j(o_{k,j}-b_j-G_j(x(\lambda_k)))^2\big)^{1/2}$ is summable. With weights $w_j>0$ and a base step $\alpha>0$, from any $\lambda_0\ge0$ the regulator runs
--   $$\lambda_{k+1,j}=\min\Big(h_j,\ \max\big(\ell_j,\ \lambda_{k,j}+\alpha w_j(o_{k,j}-B_j)\big)\Big),\qquad\alpha\sum_jw_j\|g_j\|^2<2\mu .$$
--   Then there is a corridor equilibrium $(\bar\lambda,\bar x)$ for the shifted budget $B-b$: $\ell\le\bar\lambda\le h$, $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$, $G_j(\bar x)\ge B_j-b_j$ whenever $\bar\lambda_j>\ell_j$, and $G_j(\bar x)\le B_j-b_j$ whenever $\bar\lambda_j<h_j$. Moreover $\lambda_k\to\bar\lambda$ and:
--
--   1. the true emissions converge, $G_j(x(\lambda_k))\to G_j(\bar x)$, and the measurements converge, $o_{k,j}\to G_j(\bar x)+b_j$;
--   2. if $\bar\lambda_j<h_j$, then for every $\varepsilon>0$, eventually $G_j(x(\lambda_k))\le B_j-b_j+\varepsilon$ and $o_{k,j}\le B_j+\varepsilon$;
--   3. if $\bar\lambda_j>\ell_j$, then for every $\varepsilon>0$, eventually $G_j(x(\lambda_k))\ge B_j-b_j-\varepsilon$ and $o_{k,j}\ge B_j-\varepsilon$.
--
--   The measurements behave as if the cap $B_j$ were enforced, but the true emissions are governed by the effective cap $B_j-b_j$. Over-measurement ($b_j>0$) tightens the cap by $b_j$, and under-measurement ($b_j<0$) loosens it by $|b_j|$. Summable random errors average out, while the systematic part passes one-for-one into the effective cap. No feasibility assumption on the budgets is needed.
--
--   **Formalization Note** Equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Summability is Mathlib's `Summable` for the real sequence $\nu_k$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (pricing rules robust to uncertain emission parameters; several pollutants); Section 1, p. 3 (ETS-II for road transport; price corridors); Section 6.1, p. 36 (edge length used as a proxy for emissions); Section 5.3, p. 33 (market equilibria of tradable credit schemes)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- With measurements carrying a constant bias b_j plus summable weighted errors, corridor trial-and-error pricing with steps α w_j converges to a corridor equilibrium for the shifted budget B − b. -/
theorem section_7_price_corridor_noisy_separate_steps_measurement_bias (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (b : J → ℝ) (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (hlohi : ∀ j, lo j ≤ hi j) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, w j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * w j * (obs k j - B j))))
    (hnoise : Summable fun k =>
      Real.sqrt (∑ j, w j * (obs k j - b j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, lo j ≤ lb j ∧ lb j ≤ hi j) ∧
      xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lo j < lb j → B j - b j ≤ Inst.totalExt (Inst.constExt g) j xb) ∧
      (∀ j, lb j < hi j → Inst.totalExt (Inst.constExt g) j xb ≤ B j - b j) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
        (nhds (Inst.totalExt (Inst.constExt g) j xb + b j))) ∧
      (∀ j, lb j < hi j → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j - b j + ε ∧ obs k j ≤ B j + ε) ∧
      (∀ j, lo j < lb j → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        B j - b j - ε ≤ Inst.totalExt (Inst.constExt g) j (xs (lam k)) ∧ B j - ε ≤ obs k j) := by sorry

end CarbonPricingTraffic
