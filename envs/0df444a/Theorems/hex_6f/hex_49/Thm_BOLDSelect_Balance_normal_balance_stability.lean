-- Prove2me | Theorems.hex_6f.hex_49.Thm_BOLDSelect_Balance_normal_balance_stability
-- name    : BOLDSelect.Balance.normal_balance_stability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:50:29.508644+00:00
-- url     : https://prove2.me/theorems/6f49b2bf-33ad-5535-a572-e64abcc69988
-- title:
--   Local Lipschitz stability of the normal optimality conditions (7)-(8)
-- statement:
--   Quantitative (local Lipschitz) stability of the large-deviations optimality conditions for normal sampling distributions.
--
--   Let $\lambda_x^2>0$ be the variances and $\mu_x$ the means, with $\mu_x\neq\mu_{x^*}$ for $x\neq x^*$. Let $\alpha$ be a strictly positive allocation with $\sum_x\alpha_x=1$ that satisfies the normal optimality conditions:
--
--   1. the total balance condition (7), $\dfrac{\alpha_{x^*}^2}{\lambda_{x^*}^2}=\displaystyle\sum_{x\neq x^*}\frac{\alpha_x^2}{\lambda_x^2}$;
--   2. the individual balance conditions (8): the quantities $G_x(\alpha)$ are equal for all $x\neq x^*$, where
--   $$
--   G_x(p)=\frac{(\mu_x-\mu_{x^*})^2}{\lambda_{x^*}^2/p_{x^*}+\lambda_x^2/p_x}.
--   $$
--
--   Fix a suboptimal $z$. Then there are constants $K$ and $r>0$ such that every vector $p$ with $|p_x-\alpha_x|<r$ for all $x$ satisfies, for all $x$,
--   $$
--   |p_x-\alpha_x|\le K\Big(\Big|\sum_xp_x-1\Big|+\Big|\frac{p_{x^*}^2}{\lambda_{x^*}^2}-\sum_{x\ne x^*}\frac{p_x^2}{\lambda_x^2}\Big|+\sum_{x\neq x^*}\big|G_x(p)-G_z(p)\big|\Big).
--   $$
--
--   So near the optimal allocation, an allocation that satisfies conditions (7)–(8) up to an error $\varepsilon$ is within $O(\varepsilon)$ of the optimum. This turns rates of convergence for the optimality conditions (Theorems 3–4 with rates) into a rate of convergence for the allocation $N^n/n$ itself.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, normal optimality conditions (7)-(8), p. 3371, and the claim that BOLD learns the optimal allocation by learning (5)-(6), pp. 3371-3375.

import Mathlib

open Filter Topology
open scoped NNReal

namespace BOLDSelect.Balance

theorem normal_balance_stability {M : ℕ} (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (μ : Fin M → ℝ) (xstar : Fin M) (hμ : ∀ x, x ≠ xstar → μ x ≠ μ xstar)
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) (h1 : ∑ x, α x = 1)
    (h7 : α xstar ^ 2 / (s xstar : ℝ) = ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 / (s x : ℝ))
    (h8 : ∀ x y, x ≠ xstar → y ≠ xstar →
        (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x) =
        (μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s y : ℝ) / α y))
    (z : Fin M) (hz : z ≠ xstar) :
    ∃ K r : ℝ, 0 < r ∧ ∀ p : Fin M → ℝ, (∀ x, |p x - α x| < r) → ∀ x,
      |p x - α x| ≤ K * (|∑ x, p x - 1| +
        |p xstar ^ 2 / (s xstar : ℝ) - ∑ x ∈ Finset.univ.erase xstar, p x ^ 2 / (s x : ℝ)| +
        ∑ x ∈ Finset.univ.erase xstar,
          |(μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / p xstar + (s x : ℝ) / p x) -
            (μ z - μ xstar) ^ 2 / ((s xstar : ℝ) / p xstar + (s z : ℝ) / p z)|) := by sorry

end BOLDSelect.Balance
