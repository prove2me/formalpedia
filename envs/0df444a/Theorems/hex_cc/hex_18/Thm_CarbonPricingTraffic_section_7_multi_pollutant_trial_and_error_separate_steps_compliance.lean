-- Prove2me | Theorems.hex_cc.hex_18.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_compliance
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_compliance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:33:19.638264+00:00
-- url     : https://prove2.me/theorems/cc181707-39fa-5fae-b1d6-ab2e77222bc0
-- title:
--   Trial-and-error multi-pollutant pricing with pollutant-specific steps meets feasible budgets asymptotically
-- statement:
--   **Trial-and-error multi-pollutant pricing with pollutant-specific step sizes meets every feasible budget asymptotically.**
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). For each pollutant $j\in J$ let $g_j\in\mathbb R^P$ be constant emission factors with total emissions $G_j(x)=\sum_pg_{j,p}x_p$, and let $B\in\mathbb R^J$ be a budget vector that some feasible flow respects (a feasible budget in the sense of Definition 2.2). For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$. Fix positive weights $w_j>0$ and a base step $\alpha>0$. Starting from any $\lambda_0\ge0$, update each price by its own excess emissions with its own step size $\alpha w_j$:
--   $$\lambda_{k+1,j}=\max\Big(0,\ \lambda_{k,j}+\alpha w_j\big(G_j(x(\lambda_k))-B_j\big)\Big),\qquad\alpha\sum_jw_j\|g_j\|^2<2\mu.$$
--   Then there is a feasible flow $x^*$ respecting $B$ such that:
--
--   1. the realized flows converge to it: $\|x(\lambda_k)-x^*\|^2\to0$;
--   2. emissions converge: $G_j(x(\lambda_k))\to G_j(x^*)\le B_j$ for every pollutant $j$;
--   3. compliance holds asymptotically: for every $\varepsilon>0$, from some round on $G_j(x(\lambda_k))\le B_j+\varepsilon$ for all $j$ simultaneously.
--
--   Regulators of different pollutants can therefore choose their step sizes independently, for instance to reflect different units or reaction speeds. Only the weighted constant $\sum_jw_j\|g_j\|^2$ has to stay below $2\mu/\alpha$. With $w\equiv1$ this is the compliance result for a common step size.
--
--   **Formalization Note** Equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`; budget feasibility is `Inst.Respects`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Definition 2.2, p. 9; Section 5.3, pp. 33-34 (market equilibria of tradable credit schemes); Section 7 (Conclusion), p. 40 (robust pricing rules; several pollutants)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Trial-and-error multi-pollutant pricing with pollutant-specific step sizes α w_j converges to a budget-respecting flow and achieves asymptotic compliance. -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_compliance (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (hfeas : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g) B y)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, w j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∃ xstar ∈ N.feasible, N.Respects (Inst.constExt g) B xstar ∧
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) Filter.atTop (nhds 0) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xstar))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, ∀ j,
        Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j + ε := by sorry

end CarbonPricingTraffic
