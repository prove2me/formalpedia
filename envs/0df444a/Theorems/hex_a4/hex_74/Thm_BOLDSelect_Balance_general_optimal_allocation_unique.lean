-- Prove2me | Theorems.hex_a4.hex_74.Thm_BOLDSelect_Balance_general_optimal_allocation_unique
-- name    : BOLDSelect.Balance.general_optimal_allocation_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:07:21.547158+00:00
-- url     : https://prove2.me/theorems/a474cb8e-ee97-554d-a3fb-ac4c0c327183
-- title:
--   Uniqueness of the optimal static allocation of problem (2) (general families)
-- statement:
--   The optimal static allocation of problem (2) is unique, for general sampling families.
--
--   Let the sampling families satisfy the standing parameter-space convention and Assumptions 1–2, with a unique best alternative $x^*$ and at least one other alternative. For an allocation $\gamma\ge0$ and $x\ne x^*$ let
--
--   $$
--   \Gamma_x(\gamma)=\inf_{v\in[\mu_x,\mu_{x^*}]}\big(\gamma_{x^*}I_{x^*}(v;\mu_{x^*})+\gamma_xI_x(v;\mu_x)\big)
--   $$
--
--   be the pairwise rate (4). Call an allocation $\alpha$ with $\sum_x\alpha_x=1$ optimal for (2) if, for every allocation $\gamma\ge0$ with $\sum_x\gamma_x=1$ and every $x\ne x^*$, there is $y\ne x^*$ with $\Gamma_y(\gamma)\le\Gamma_x(\alpha)$; equivalently, $\min_{y\ne x^*}\Gamma_y(\gamma)\le\min_{x\ne x^*}\Gamma_x(\alpha)$. If $\alpha$ and $\beta$ are both positive optimal allocations with total mass $1$, then
--
--   $$
--   \alpha=\beta .
--   $$
--
--   The source speaks of "the" optimal static allocation and of the KKT conditions (5)–(6) that characterise it (pp. 3370–3371). This theorem justifies the definite article for general families. No strict convexity of the rate functions is needed: the first-order conditions at the minimiser in (4) suffice. Combined with the convergence theorem for BOLD, it identifies the limit of BOLD's empirical allocation as the unique optimal allocation.
--
--   **Formalization Note** The rates are the $[0,\infty]$-valued `rateE`, and optimality is stated in the same $\forall x\,\exists y$ form as in the other optimality theorems of the mission.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2), pairwise rates (4) and optimality conditions (5)-(6), pp. 3370-3371 (the optimal static allocation of Glynn and Juneja 2004).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem general_optimal_allocation_unique {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (hne : ∃ x, x ≠ xstar)
    (α β : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (hβ : ∀ x, 0 < β x) (hβ1 : ∑ x, β x = 1)
    (hoptα : ∀ γ : Fin M → ℝ, (∀ x, 0 ≤ γ x) → ∑ x, γ x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
      (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (γ y) * rateE Fam y v (μ y)) ≤
      (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x)))
    (hoptβ : ∀ γ : Fin M → ℝ, (∀ x, 0 ≤ γ x) → ∑ x, γ x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
      (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (γ y) * rateE Fam y v (μ y)) ≤
      (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (β x) * rateE Fam x v (μ x))) :
    α = β := by sorry

end BOLDSelect.Balance
