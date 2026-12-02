-- Prove2me | Theorems.hex_61.hex_d8.Thm_BOLDSelect_Balance_general_optimal_individual_balance
-- name    : BOLDSelect.Balance.general_optimal_individual_balance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:14:17.795202+00:00
-- url     : https://prove2.me/theorems/61d88db7-9a24-5c1c-bc10-be14e4d9150f
-- title:
--   Optimality condition (6) is necessary: equal pairwise rates (general families)
-- statement:
--   Optimality condition (6) is necessary for general sampling families: at a positive optimal allocation of problem (2), all pairwise rates are equal.
--
--   Let the sampling families satisfy the standing parameter-space convention and Assumptions 1–2, with a unique best alternative $x^*$. For an allocation $\gamma\ge0$ and $x\ne x^*$ let
--
--   $$
--   \Gamma_x(\gamma)=\inf_{v\in[\mu_x,\mu_{x^*}]}\big(\gamma_{x^*}I_{x^*}(v;\mu_{x^*})+\gamma_xI_x(v;\mu_x)\big)
--   $$
--
--   be the pairwise rate (4). Let $\alpha$ be an allocation with $\alpha_x>0$ for every $x$ and $\sum_x\alpha_x=1$. Suppose $\alpha$ is optimal for (2): for every allocation $\gamma\ge0$ with $\sum_x\gamma_x=1$ and every $x\ne x^*$, there is $y\ne x^*$ with $\Gamma_y(\gamma)\le\Gamma_x(\alpha)$. Then for all $x,y\ne x^*$,
--
--   $$
--   \Gamma_x(\alpha)=\Gamma_y(\alpha).
--   $$
--
--   This is the necessity half of condition (6) of the source (p. 3371): the optimal allocation balances the error rates of all pairwise comparisons between $x^*$ and its competitors. The source quotes (5)–(6) from Glynn and Juneja (2004) as the KKT conditions of (2). Here (6) is derived for general families from the parameter-space convention and Assumptions 1–2 alone, without strict convexity of the rate functions. Earlier theorems of the mission proved the same condition for gamma, Poisson and Bernoulli families via closed forms.
--
--   **Formalization Note** The rates are the $[0,\infty]$-valued `rateE`, and optimality is stated in the same $\forall x\,\exists y$ form as in the other optimality theorems of the mission.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2), pairwise rates (4) and optimality condition (6), p. 3371 (KKT conditions of Glynn and Juneja 2004).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem general_optimal_individual_balance {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (hopt : ∀ γ : Fin M → ℝ, (∀ x, 0 ≤ γ x) → ∑ x, γ x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
      (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (γ y) * rateE Fam y v (μ y)) ≤
      (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x))) :
    ∀ x y, x ≠ xstar → y ≠ xstar →
      (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x)) =
      (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α y) * rateE Fam y v (μ y)) := by sorry

end BOLDSelect.Balance
