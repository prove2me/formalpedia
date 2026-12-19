-- Prove2me | Theorems.hex_7f.hex_b3.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_travel_time_revenue_convergence
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_travel_time_revenue_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:03:39.600173+00:00
-- url     : https://prove2.me/theorems/7fb3f9aa-414a-51c2-8f73-077c9c68b7a4
-- title:
--   Noisy corridor pricing with pollutant-specific steps: travel times, total travel time and charge revenue converge
-- statement:
--   **Under noisy corridor trial-and-error pricing with pollutant-specific step sizes, travel times, total travel time and charge revenue converge, and so does the revenue computed from the measurements.**
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $0\le\ell_j\le h_j$. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$.
--
--   Fix weights $w_j>0$ and a base step $\alpha>0$. The regulator observes measurements $o_{k,j}$ and updates each price with its own step $\alpha w_j$, from any $\lambda_0\ge0$:
--   $$\lambda_{k+1,j}=\min\Big(h_j,\ \max\big(\ell_j,\ \lambda_{k,j}+\alpha w_j(o_{k,j}-B_j)\big)\Big),\qquad\alpha\sum_jw_j\|g_j\|^2<2\mu .$$
--   Assume the weighted measurement errors $\nu_k=\big(\sum_jw_j(o_{k,j}-G_j(x(\lambda_k)))^2\big)^{1/2}$ are summable.
--   Then there is a corridor equilibrium $(\bar\lambda,\bar x)$, with $\ell\le\bar\lambda\le h$, $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$, $G_j(\bar x)\ge B_j$ whenever $\bar\lambda_j>\ell_j$, and $G_j(\bar x)\le B_j$ whenever $\bar\lambda_j<h_j$, such that $\lambda_k\to\bar\lambda$ and:
--
--   1. path travel times converge: $\tau_p(x(\lambda_k))\to\tau_p(\bar x)$ for every path $p$;
--   2. total travel time converges:
--   $$\sum_p\tau_p(x(\lambda_k))\,x_p(\lambda_k)\ \longrightarrow\ \sum_p\tau_p(\bar x)\,\bar x_p ;$$
--   3. the revenue of the emission charges converges to its value at the corridor equilibrium:
--   $$\sum_j\lambda_{k,j}\,G_j(x(\lambda_k))\ \longrightarrow\ \sum_j\bar\lambda_jG_j(\bar x) ;$$
--   4. the revenue computed from the measured emissions has the same limit:
--   $$\sum_j\lambda_{k,j}\,o_{k,j}\ \longrightarrow\ \sum_j\bar\lambda_jG_j(\bar x) .$$
--
--   Section 6.2 of the source evaluates pricing by the total emission and the total travel time $\sum_p\tau_p(x)x_p$. This result shows that, along decentralized trial-and-error pricing, both indicators and the regulator's revenue settle at their market-equilibrium values. For pollutants whose limit price lies strictly inside the corridor, $G_j(\bar x)=B_j$, so their contribution to the limiting revenue is $\bar\lambda_jB_j$. A binding floor or ceiling changes this only through the corresponding $G_j(\bar x)$. Summable measurement errors do not affect these limits. With $w\equiv1$ this is the common-step case.
--
--   **Formalization Note** Equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Since $\ell\ge0$, all iterates are nonnegative. Continuity of $\tau$ is only required on the feasible set, and the realized flows lie in that set. Summability is Mathlib's `Summable` for the real sequence $\nu_k$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 6.2, p. 36 (total emission and total travel time as evaluation measures); Section 1, p. 3 (ETS-II for road transport; price corridors); Section 5.3, p. 33 (tradable credit schemes and market equilibria); Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under noisy corridor trial-and-error pricing with steps α w_j and summable weighted measurement errors, path travel times, the total travel time and the charge revenue (from true or measured emissions) converge to their values at a corridor equilibrium. -/
theorem section_7_price_corridor_noisy_separate_steps_travel_time_revenue_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
      (∀ ip, Filter.Tendsto (fun k => τ (xs (lam k)) ip) Filter.atTop (nhds (τ xb ip))) ∧
      Filter.Tendsto (fun k => ∑ ip, τ (xs (lam k)) ip * xs (lam k) ip) Filter.atTop
        (nhds (∑ ip, τ xb ip * xb ip)) ∧
      Filter.Tendsto (fun k => ∑ j, lam k j * Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (∑ j, lb j * Inst.totalExt (Inst.constExt g) j xb)) ∧
      Filter.Tendsto (fun k => ∑ j, lam k j * obs k j) Filter.atTop
        (nhds (∑ j, lb j * Inst.totalExt (Inst.constExt g) j xb)) := by sorry

end CarbonPricingTraffic
