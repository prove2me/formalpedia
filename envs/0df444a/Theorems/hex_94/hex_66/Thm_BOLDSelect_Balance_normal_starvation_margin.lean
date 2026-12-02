-- Prove2me | Theorems.hex_94.hex_66.Thm_BOLDSelect_Balance_normal_starvation_margin
-- name    : BOLDSelect.Balance.normal_starvation_margin
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:08:45.425964+00:00
-- url     : https://prove2.me/theorems/9466e812-8775-5b65-bc7c-ec9a336f5696
-- title:
--   Strict starvation margin at the normal optimal allocation (7)-(8)
-- statement:
--   A strict margin at the normal optimal allocation. If $\alpha$ satisfies the normal optimality conditions (7)–(8), then for every suboptimal $z$ a certain weighted sum over the other suboptimal alternatives is strictly below $1$. This inequality controls how long a suboptimal alternative can go unsampled under BOLD.
--
--   Let alternatives $x$ have variances $\lambda_x^2>0$ and means $\mu_x$, with a designated best alternative $x^*$ and $\mu_x\ne\mu_{x^*}$ for $x\ne x^*$. Let $\alpha$ be an allocation with $\alpha_x>0$ for all $x$ satisfying
--
--   1. the total balance condition (7): $\alpha_{x^*}^2/\lambda_{x^*}^2=\sum_{x\ne x^*}\alpha_x^2/\lambda_x^2$;
--   2. the individual balance conditions (8): $(\mu_x-\mu_{x^*})^2/(\lambda_{x^*}^2/\alpha_{x^*}+\lambda_x^2/\alpha_x)$ is the same for all $x\ne x^*$.
--
--   Then for every $z\ne x^*$,
--
--   $$
--   \frac{\lambda_{x^*}^4}{\alpha_{x^*}^3}\sum_{y\ne x^*,z}\frac{\alpha_y^3}{\lambda_y^4}\left(\frac{(\mu_y-\mu_{x^*})^2}{(\mu_z-\mu_{x^*})^2}-1\right)^+<1 .
--   $$
--
--   In the proof outline of Theorem 4 (p. 3375), the source bounds "the number of samples of any $y\ne z$ in between two samples of $z$" and the number of samples of $x^*$ in between. While $z$ is not sampled, the samples of $x^*$ raise $\Gamma_{x^*,z}$ relative to $\Gamma_{x^*,y}$ for alternatives $y$ farther from $x^*$ than $z$. The total balance condition ties those samples of $x^*$ to the samples of the other $y$. The left side above is the resulting feedback coefficient at the optimal allocation. Because it is strictly below $1$, the feedback cannot sustain a long run without $z$.
--
--   **Formalization Note** Variances are nonnegative reals `s x` with `s x ≠ 0`, so $\lambda_x^4$ is `(s x)^2`. The positive part is `max (·) 0`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, conditions (7)-(8), p. 3371; proof outline of Theorem 4, p. 3375 (number of samples of x* and of y != z between two samples of z).

import Mathlib

open scoped NNReal

namespace BOLDSelect.Balance

theorem normal_starvation_margin {M : ℕ} (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (μ : Fin M → ℝ) (xstar : Fin M) (hμ : ∀ x, x ≠ xstar → μ x ≠ μ xstar)
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x)
    (h7 : α xstar ^ 2 / s xstar = ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 / s x)
    (h8 : ∀ x y, x ≠ xstar → y ≠ xstar →
      (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x) =
      (μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s y : ℝ) / α y))
    (z : Fin M) (hz : z ≠ xstar) :
    (s xstar : ℝ) ^ 2 / α xstar ^ 3 *
      ∑ y ∈ (Finset.univ.erase xstar).erase z,
        α y ^ 3 / (s y : ℝ) ^ 2 * max ((μ y - μ xstar) ^ 2 / (μ z - μ xstar) ^ 2 - 1) 0 < 1 := by sorry

end BOLDSelect.Balance
