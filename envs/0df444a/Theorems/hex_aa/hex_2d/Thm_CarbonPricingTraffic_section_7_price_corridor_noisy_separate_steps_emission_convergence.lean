-- Prove2me | Theorems.hex_aa.hex_2d.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_emission_convergence
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_emission_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:52:48.06816+00:00
-- url     : https://prove2.me/theorems/aa2d0e22-8dc0-551f-b3db-18f7b1d1802d
-- title:
--   Noisy corridor pricing with pollutant-specific steps: true and measured emissions converge; caps met below the ceiling, exhausted above the floor
-- statement:
--   **Under noisy corridor trial-and-error pricing with pollutant-specific step sizes, true and measured emissions converge, and each cap is met or exhausted according to whether the price ends below the ceiling or above the floor.**
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j\in\mathbb R$, and price corridors $0\le\ell_j\le h_j$. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$.
--
--   Fix weights $w_j>0$ and a base step $\alpha>0$. The regulator observes measurements $o_{k,j}$ of the emissions and updates each price with its own step $\alpha w_j$, from any $\lambda_0\ge0$:
--   $$\lambda_{k+1,j}=\min\Big(h_j,\ \max\big(\ell_j,\ \lambda_{k,j}+\alpha w_j(o_{k,j}-B_j)\big)\Big),\qquad\alpha\sum_jw_j\|g_j\|^2<2\mu .$$
--   Assume the measurement errors, measured in the weighted norm $\nu_k=\big(\sum_jw_j(o_{k,j}-G_j(x(\lambda_k)))^2\big)^{1/2}$, are summable. Then there is a corridor equilibrium $(\bar\lambda,\bar x)$ with $\ell\le\bar\lambda\le h$, $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$, $G_j(\bar x)\ge B_j$ whenever $\bar\lambda_j>\ell_j$, and $G_j(\bar x)\le B_j$ whenever $\bar\lambda_j<h_j$, such that $\lambda_k\to\bar\lambda$ and:
--
--   1. the true emissions converge: $G_j(x(\lambda_k))\to G_j(\bar x)$ for every $j$;
--   2. the measured emissions converge to the same limits: $o_{k,j}\to G_j(\bar x)$ for every $j$;
--   3. **cap compliance below the ceiling:** if $\bar\lambda_j<h_j$, then for every $\varepsilon>0$, from some round on, $G_j(x(\lambda_k))\le B_j+\varepsilon$ and $o_{k,j}\le B_j+\varepsilon$;
--   4. **budget exhaustion above the floor:** if $\bar\lambda_j>\ell_j$, then for every $\varepsilon>0$, from some round on, $G_j(x(\lambda_k))\ge B_j-\varepsilon$ and $o_{k,j}\ge B_j-\varepsilon$.
--
--   A binding ceiling is the only way a cap can end up violated in the limit, and a binding floor the only way it can end up slack. In all other cases emissions settle at the cap. This holds for the true emissions and also for the regulator's measurements. With $w\equiv1$ this is the common-step result.
--
--   **Formalization Note** Equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Summability is Mathlib's `Summable` for the real sequence $\nu_k$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; pricing rules robust to uncertain parameters); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under noisy corridor trial-and-error pricing with steps α w_j and summable weighted measurement errors, true and measured emissions converge to those of a corridor equilibrium; caps are eventually met up to ε below the ceiling and exhausted up to ε above the floor. -/
theorem section_7_price_corridor_noisy_separate_steps_emission_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (hlohi : ∀ j, lo j ≤ hi j) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, w j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * w j * (obs k j - B j))))
    (hnoise : Summable fun k =>
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, lo j ≤ lb j ∧ lb j ≤ hi j) ∧
      xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lo j < lb j → B j ≤ Inst.totalExt (Inst.constExt g) j xb) ∧
      (∀ j, lb j < hi j → Inst.totalExt (Inst.constExt g) j xb ≤ B j) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
        (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, lb j < hi j → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j + ε ∧ obs k j ≤ B j + ε) ∧
      (∀ j, lo j < lb j → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        B j - ε ≤ Inst.totalExt (Inst.constExt g) j (xs (lam k)) ∧ B j - ε ≤ obs k j) := by sorry

end CarbonPricingTraffic
