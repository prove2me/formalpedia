-- Prove2me | Theorems.hex_59.hex_e7.Thm_BOLDSelect_Balance_bernoulli_optimal_individual_balance
-- name    : BOLDSelect.Balance.bernoulli_optimal_individual_balance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:35:01.180211+00:00
-- url     : https://prove2.me/theorems/59e72e4b-d5a1-571f-8896-c79ed0511504
-- title:
--   Bernoulli families: optimal allocations satisfy the individual balance (6)
-- statement:
--   For Bernoulli sampling distributions, an optimal allocation of problem (2) satisfies the individual balance condition (6).
--
--   Let the alternatives have Bernoulli sampling distributions with success probabilities $\mu_x\in(0,1)$, and let $x^*$ be the unique best alternative: $\mu_x<\mu_{x^*}$ for every $x\ne x^*$. For an allocation $\gamma$ and $x\ne x^*$, the pairwise large-deviations rate (4) is
--
--   $$
--   \Gamma_x(\gamma)=\inf_{v\in[\mu_x,\mu_{x^*}]}\Big\{\gamma_{x^*}K(v\,\|\,\mu_{x^*})+\gamma_xK(v\,\|\,\mu_x)\Big\},
--   $$
--
--   where $K(v\|\theta)=v\log\frac v\theta+(1-v)\log\frac{1-v}{1-\theta}$ is the Bernoulli rate function, the binary Kullback–Leibler divergence.
--
--   Let $\alpha$ be a positive allocation with $\sum_x\alpha_x=1$ that is optimal among positive allocations. That is, for every positive $\beta$ with $\sum_x\beta_x=1$ and every $x\ne x^*$ there is $y\ne x^*$ with $\Gamma_y(\beta)\le\Gamma_x(\alpha)$. Then all pairwise rates of $\alpha$ coincide:
--
--   $$
--   \Gamma_x(\alpha)=\Gamma_y(\alpha)\qquad\text{for all }x,y\ne x^* .
--   $$
--
--   This is the individual balance condition (6) of Glynn and Juneja (2004), which the source uses to characterise the optimal allocation and which BOLD learns (Theorem 4). It covers the classical setting of selecting the alternative with the highest success probability.
--
--   **Formalization Note** Rates are written in $[0,\infty]$ with `rateE`, as in `balance_conditions_optimal`. The family is `Fam x θ = ofReal (1 - c) • dirac 0 + ofReal c • dirac 1` with `c = max 0 (min 1 θ)`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2), rates (4), optimality conditions (5)-(6) after Glynn and Juneja (2004), pp. 3370-3371; Theorem 4, p. 3374.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bernoulli_optimal_individual_balance {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (μ : Fin M → ℝ) (hμ01 : ∀ x, 0 < μ x ∧ μ x < 1) (xstar : Fin M)
    (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (hopt : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar →
      ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x))) :
    ∀ x y, x ≠ xstar → y ≠ xstar →
      (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x)) =
      (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α y) * rateE Fam y v (μ y)) := by sorry

end BOLDSelect.Balance
