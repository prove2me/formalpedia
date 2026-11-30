-- Prove2me | Theorems.hex_84.hex_fc.Thm_RobustOpt2009_RobustMDP_RobustDP_rows_hausdorff_continuity
-- name    : RobustOpt2009.RobustMDP.RobustDP.rows_hausdorff_continuity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:43:55.097294+00:00
-- url     : https://prove2.me/theorems/84fc9d1b-9897-5bc7-ae75-35b533a7bbcd
-- title:
--   Hausdorff-Lipschitz continuity of the robust value in the uncertainty sets
-- statement:
--   Lipschitz continuity of the robust value function with respect to the uncertainty sets in the Hausdorff ($\ell_1$) sense, with an explicit constant.
--
--   Let $M$ and $M'$ be finite-horizon robust Markov decision models with $n$ states, $m\ge1$ actions and horizon $N$, sharing the same stage costs $c_t(i,a)$ and terminal cost $c_N$, with $|c_t(i,a)|\le C$ (where $C\ge0$) and $|c_N(i)|\le C_N$. Suppose their uncertainty sets are $\delta$-close in the Hausdorff sense for the $\ell_1$-norm: every row of $\mathcal P'_t(i,a)$ is within $\ell_1$-distance $\delta$ of some row of $\mathcal P_t(i,a)$, and vice versa. Then the robust value functions of (13.3.1) satisfy
--   $$
--   \big|v'^*_t(i)-v^*_t(i)\big|\ \le\ (N-t)^+\,\delta\,\big(C_N+NC\big)\qquad\text{for all } t,\ i .
--   $$
--
--   The uncertainty sets of Section 13.2 are estimated from data (Example 13.2.1), so they are known only approximately. This statement shows that the optimal value of the Robust Counterpart (13.2.3), computed by the robust Bellman recursion, depends Lipschitz-continuously on the uncertainty sets. The constant grows linearly in the horizon and in the magnitude of the costs.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1 recursion (13.3.1), pp. 349-350; Section 13.2 uncertainty models and Example 13.2.1 (sets estimated from data), pp. 347-348. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem rows_hausdorff_continuity {n m N : ℕ} [Nonempty (Fin m)] (M M' : Robust.Model n m N)
    (hD : M'.toData = M.toData) (δ C CT : ℝ) (hC0 : 0 ≤ C)
    (h1 : ∀ t i a, ∀ q ∈ M'.rows t i a, ∃ p ∈ M.rows t i a, ∑ j, |q j - p j| ≤ δ)
    (h2 : ∀ t i a, ∀ p ∈ M.rows t i a, ∃ q ∈ M'.rows t i a, ∑ j, |p j - q j| ≤ δ)
    (hc : ∀ t i a, |M.cost t i a| ≤ C) (hT : ∀ i, |M.terminal i| ≤ CT) :
    ∀ (t : ℕ) (i : Fin n),
      |Robust.robustValue M' t i - Robust.robustValue M t i| ≤
        ((N - t : ℕ) : ℝ) * (δ * (CT + N * C)) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
