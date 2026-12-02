-- Prove2me | Theorems.hex_88.hex_3f.Thm_BOLDSelect_Balance_pairwise_rate_minimiser_iff
-- name    : BOLDSelect.Balance.pairwise_rate_minimiser_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:33:04.182384+00:00
-- url     : https://prove2.me/theorems/883f9b3f-a6df-59a2-b938-ebd495951d83
-- title:
--   The infimum in (4) is attained exactly at the solutions of (9)
-- statement:
--   The infimum in the pairwise rate (4) is attained exactly at the solutions of the first-order equation (9).
--
--   Let the sampling families satisfy the standing parameter-space convention and Assumptions 1–2, with a unique best alternative $x^*$. Fix $x\ne x^*$ and an allocation $\alpha$ with $\alpha_{x^*}>0$ and $\alpha_x>0$. For $v\in[\mu_x,\mu_{x^*}]$ the following are equivalent:
--
--   1. $v$ attains the infimum in (4):
--   $$\inf_{u\in[\mu_x,\mu_{x^*}]}\big(\alpha_{x^*}I_{x^*}(u;\mu_{x^*})+\alpha_xI_x(u;\mu_x)\big)=\alpha_{x^*}I_{x^*}(v;\mu_{x^*})+\alpha_xI_x(v;\mu_x);$$
--   2. $v$ solves (9):
--   $$\alpha_{x^*}D_{x^*}(v;\mu_{x^*})+\alpha_xD_x(v;\mu_x)=0 .$$
--
--   This makes precise the sentence of the source (p. 3371): "the solution to (4) is governed by the equation $\alpha_{x^*}D_{x^*}(u;\mu_{x^*})+\alpha_xD_x(u;\mu_x)=0$ (9)". Equation (10), which BOLD evaluates, is the plug-in version of (9) with sample means and sample sizes. In particular, no solution of (9) lies at an endpoint $\mu_x$ or $\mu_{x^*}$.
--
--   **Formalization Note** The rates are the $[0,\infty]$-valued `rateE`, and $D$ is `rateD`, the derivative of the rate function in its first argument. On $[\mu_x,\mu_{x^*}]$ both rates are finite by the parameter-space convention.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2-3, pairwise rate (4), p. 3370, and equation (9), p. 3371 ('the solution to (4) is governed by the equation (9)').

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem pairwise_rate_minimiser_iff {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (x : Fin M) (hx : x ≠ xstar) (α : Fin M → ℝ) (h1 : 0 < α xstar) (h2 : 0 < α x)
    (v : ℝ) (hv : v ∈ Icc (μ x) (μ xstar)) :
    (⨅ u ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar u (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x u (μ x)) =
      ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x) ↔
    α xstar * rateD Fam xstar v (μ xstar) + α x * rateD Fam x v (μ x) = 0 := by sorry

end BOLDSelect.Balance
