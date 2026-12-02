-- Prove2me | Theorems.hex_8c.hex_20.Thm_BOLDSelect_Balance_pairwise_rate_concave
-- name    : BOLDSelect.Balance.pairwise_rate_concave
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:39:58.482001+00:00
-- url     : https://prove2.me/theorems/8c20f47b-8361-5547-85ef-d9b4f2dafd81
-- title:
--   Problem (2) is a convex program: the rates (4) are concave in the allocation
-- statement:
--   The static allocation problem (2) is a convex program: the pairwise rates (4), and hence the overall rate $\Gamma(\alpha;\mu)=\min_{x\ne x^*}\Gamma_x$, are concave functions of the allocation.
--
--   Let $\mathrm{Fam}$ be any sampling families with means $\mu$ and a designated alternative $x^*$, and write $I_x(\cdot;\mu_x)$ for the $[0,\infty]$-valued rate functions. For an allocation $\gamma\ge0$ and $x\ne x^*$ let
--
--   $$
--   \Gamma_x(\gamma)=\inf_{v\in[\mu_x,\mu_{x^*}]}\big(\gamma_{x^*}I_{x^*}(v;\mu_{x^*})+\gamma_xI_x(v;\mu_x)\big),\qquad \Gamma(\gamma)=\min_{x\ne x^*}\Gamma_x(\gamma).
--   $$
--
--   Then for all allocations $\alpha,\beta\ge0$ and every $t\in[0,1]$:
--
--   1. for every $x$,
--   $$t\,\Gamma_x(\alpha)+(1-t)\,\Gamma_x(\beta)\le\Gamma_x\big(t\alpha+(1-t)\beta\big);$$
--   2. likewise,
--   $$t\,\Gamma(\alpha)+(1-t)\,\Gamma(\beta)\le\Gamma\big(t\alpha+(1-t)\beta\big).$$
--
--   The source (p. 3369) calls the maximisation of $\Gamma(\alpha;\mu)$ over the simplex "the convex program (2)", whose solution is then characterised by the KKT conditions (5)–(6). This theorem supplies the concavity of the objective that makes (2) a convex program. It needs no assumption on the sampling distributions: each $\Gamma_x$ is an infimum of functions that are linear in $\gamma$.
--
--   **Formalization Note** All quantities are in $[0,\infty]$, with real coefficients embedded by `ENNReal.ofReal`. The minimum over $x\ne x^*$ is the infimum over `univ.erase xstar` (equal to $\infty$ if there is no other alternative).
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2) ('The convex program'), p. 3369, with pairwise rates (4), p. 3370.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem pairwise_rate_concave {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ)
    (xstar : Fin M) (α β : Fin M → ℝ) (hα : ∀ x, 0 ≤ α x) (hβ : ∀ x, 0 ≤ β x)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∀ x, ENNReal.ofReal t * (⨅ v ∈ Icc (μ x) (μ xstar),
          ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (α x) * rateE Fam x v (μ x)) +
        ENNReal.ofReal (1 - t) * (⨅ v ∈ Icc (μ x) (μ xstar),
          ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (β x) * rateE Fam x v (μ x)) ≤
        ⨅ v ∈ Icc (μ x) (μ xstar),
          ENNReal.ofReal (t * α xstar + (1 - t) * β xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (t * α x + (1 - t) * β x) * rateE Fam x v (μ x)) ∧
    ENNReal.ofReal t * (⨅ x ∈ univ.erase xstar, ⨅ v ∈ Icc (μ x) (μ xstar),
          ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (α x) * rateE Fam x v (μ x)) +
        ENNReal.ofReal (1 - t) * (⨅ x ∈ univ.erase xstar, ⨅ v ∈ Icc (μ x) (μ xstar),
          ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (β x) * rateE Fam x v (μ x)) ≤
      ⨅ x ∈ univ.erase xstar, ⨅ v ∈ Icc (μ x) (μ xstar),
          ENNReal.ofReal (t * α xstar + (1 - t) * β xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (t * α x + (1 - t) * β x) * rateE Fam x v (μ x) := by sorry

end BOLDSelect.Balance
