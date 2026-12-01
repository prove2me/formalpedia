-- Prove2me | Theorems.hex_9a.hex_ff.Thm_BOLDSelect_Balance_normal_optimal_individual_balance
-- name    : BOLDSelect.Balance.normal_optimal_individual_balance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:36:01.485907+00:00
-- url     : https://prove2.me/theorems/9aff10bd-e881-5a88-a32f-b6a27435f836
-- title:
--   Normal case: an optimal allocation satisfies the individual balance conditions (8)
-- statement:
--   For normal sampling distributions, every optimal allocation of problem (2) with positive entries satisfies the individual balance conditions (8): all pairwise rates against the best alternative are equal.
--
--   Let alternative $x\in\{1,\dots,M\}$ have normal samples with mean $\mu_x$ and variance $\lambda_x^2>0$, and let $x^*$ be the unique best alternative ($\mu_x<\mu_{x^*}$ for $x\ne x^*$). For an allocation $\gamma$ with positive entries, the rate of the pairwise comparison between $x^*$ and $x$ is
--
--   $$
--   \Gamma_x(\gamma)=\frac{(\mu_x-\mu_{x^*})^2}{2\left(\lambda_{x^*}^2/\gamma_{x^*}+\lambda_x^2/\gamma_x\right)} .
--   $$
--
--   Let $\alpha$ have positive entries with $\sum_x\alpha_x=1$, and suppose $\alpha$ is optimal among positive allocations: for every $\beta$ with $\beta_x>0$ and $\sum_x\beta_x=1$,
--
--   $$
--   \min_{y\ne x^*}\Gamma_y(\beta)\le\min_{x\ne x^*}\Gamma_x(\alpha).
--   $$
--
--   Then
--
--   $$
--   \Gamma_x(\alpha)=\Gamma_y(\alpha)\qquad\text{for all }x,y\ne x^*,
--   $$
--
--   which, after cancelling the common factor $\tfrac12$, is condition (8) of the source.
--
--   The source explains (p. 3370) that "the proportions $\alpha_x$ should be chosen in such a way as to make the error rates for all the pairwise comparisons equal ('balanced')", and states (p. 3371) that the KKT conditions of (2) include the individual balance conditions (6), whose normal form is (8). This theorem proves the necessity of (8) at an interior optimum. Together with the companion sufficiency theorem, it justifies BOLD's strategy of equalising the estimated pairwise rates.
--
--   **Formalization Note** The variances $\lambda_x^2$ are the positive reals `s x`. Optimality is stated as: for every positive allocation $\beta$ there is $y\ne x^*$ with $\Gamma_y(\beta)\le\Gamma_x(\alpha)$ for all $x\ne x^*$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2), discussion p. 3370 (error rates should be balanced), and equations (6), (8), p. 3371.

import Mathlib

open Finset Filter Topology

namespace BOLDSelect.Balance

theorem normal_optimal_individual_balance {M : ℕ} (μ s α : Fin M → ℝ) (xstar : Fin M)
    (hs : ∀ x, 0 < s x) (hμ : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (hopt : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∃ y, y ≠ xstar ∧ ∀ x, x ≠ xstar →
      (μ y - μ xstar) ^ 2 / (2 * (s xstar / β xstar + s y / β y)) ≤
      (μ x - μ xstar) ^ 2 / (2 * (s xstar / α xstar + s x / α x))) :
    ∀ x y, x ≠ xstar → y ≠ xstar →
      (μ x - μ xstar) ^ 2 / (2 * (s xstar / α xstar + s x / α x)) =
      (μ y - μ xstar) ^ 2 / (2 * (s xstar / α xstar + s y / α y)) := by sorry

end BOLDSelect.Balance
