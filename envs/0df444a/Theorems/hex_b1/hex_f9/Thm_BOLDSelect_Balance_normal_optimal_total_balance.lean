-- Prove2me | Theorems.hex_b1.hex_f9.Thm_BOLDSelect_Balance_normal_optimal_total_balance
-- name    : BOLDSelect.Balance.normal_optimal_total_balance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:40:26.854721+00:00
-- url     : https://prove2.me/theorems/b1f9d843-7c1d-5e03-8f3d-931fdae9f470
-- title:
--   Normal case: an optimal allocation satisfies the total balance condition (7)
-- statement:
--   For normal sampling distributions, every optimal allocation of problem (2) with positive entries satisfies the total balance condition (7).
--
--   Let alternative $x\in\{1,\dots,M\}$ have normal samples with mean $\mu_x$ and variance $\lambda_x^2>0$, let $x^*$ be the unique best alternative ($\mu_x<\mu_{x^*}$ for $x\ne x^*$), and assume at least one alternative $x_0\ne x^*$ exists. For an allocation $\gamma$ with positive entries, the rate of the pairwise comparison between $x^*$ and $x$ is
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
--   \Big(\frac{\alpha_{x^*}}{\lambda_{x^*}}\Big)^2=\sum_{x\ne x^*}\Big(\frac{\alpha_x}{\lambda_x}\Big)^2 ,
--   $$
--
--   which is the total balance condition (7) of the source.
--
--   The source states (p. 3371) that the KKT conditions of the allocation problem (2) consist of the total balance condition (5) and the individual balance conditions (6), and that for normal distributions (5) becomes (7) (Example 1 of Glynn and Juneja 2004). This theorem proves the necessity of (7) at an interior optimum. Together with the companion results — necessity of (8) and sufficiency of (7)–(8) — it gives the full characterisation of the normal optimal allocation that BOLD is designed to learn.
--
--   **Formalization Note** The variances $\lambda_x^2$ are the positive reals `s x`. Optimality is stated as: for every positive allocation $\beta$ there is $y\ne x^*$ with $\Gamma_y(\beta)\le\Gamma_x(\alpha)$ for all $x\ne x^*$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2) and equations (5), (7), p. 3371 (KKT conditions of (2); normal form (7), Example 1 of Glynn and Juneja 2004).

import Mathlib

open Finset Filter Topology

namespace BOLDSelect.Balance

theorem normal_optimal_total_balance {M : ℕ} (μ s α : Fin M → ℝ) (xstar : Fin M)
    (hs : ∀ x, 0 < s x) (hμ : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1) (x0 : Fin M) (hx0 : x0 ≠ xstar)
    (hopt : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∃ y, y ≠ xstar ∧ ∀ x, x ≠ xstar →
      (μ y - μ xstar) ^ 2 / (2 * (s xstar / β xstar + s y / β y)) ≤
      (μ x - μ xstar) ^ 2 / (2 * (s xstar / α xstar + s x / α x))) :
    α xstar ^ 2 / s xstar = ∑ x ∈ univ.erase xstar, α x ^ 2 / s x := by sorry

end BOLDSelect.Balance
