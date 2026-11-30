-- Prove2me | Theorems.hex_9c.hex_eb.Thm_RobustOpt2009_RobustMDP_RobustDP_rows_perturbation
-- name    : RobustOpt2009.RobustMDP.RobustDP.rows_perturbation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:12:16.555724+00:00
-- url     : https://prove2.me/theorems/9ceb0c7d-a764-5799-b03d-43c2a5d51f64
-- title:
--   Robust values under $\delta$-perturbation of the uncertainty sets
-- statement:
--   Sensitivity of the robust Bellman recursion to the uncertainty sets: enlarging the uncertainty sets by at most $\delta$ in the $\ell_1$-sense raises the robust values by at most $\delta B$ per remaining stage, where $B$ bounds the values.
--
--   Let $M$ and $M'$ be finite-horizon robust Markov decision models with $n$ states, $m\ge1$ actions, horizon $N$, the same stage costs $c_t(i,a)$ and terminal cost $c_N$, and rectangular uncertainty sets $\mathcal P_t(i,a)$, $\mathcal P'_t(i,a)\subseteq\Delta_n$. Assume that every admissible row of $M'$ is $\delta$-close to an admissible row of $M$:
--
--   $$
--   \forall q\in\mathcal P'_t(i,a)\ \ \exists p\in\mathcal P_t(i,a):\quad \sum_{j}|q(j)-p(j)|\le\delta .
--   $$
--
--   1. If the robust value function $v^*$ of $M$ from (13.3.1) satisfies $|v^*_s(j)|\le B$ for all $s,j$, then the robust value function $v'^*$ of $M'$ satisfies
--   $$
--   v'^*_t(i)\le v^*_t(i)+(N-t)^+\,\delta B\qquad\text{for all } t,i.
--   $$
--   2. If, for a fixed strategy $u$, the worst-case value function $v^u$ of $M$ from (13.3.4) satisfies $|v^u_s(j)|\le B$ for all $s,j$, then
--   $$
--   v'^u_t(i)\le v^u_t(i)+(N-t)^+\,\delta B\qquad\text{for all } t,i.
--   $$
--
--   In applying the robust Bellman recursion, the uncertainty sets — or their convex hulls — are often replaced by tractable outer approximations. This statement quantifies the resulting loss: an outer approximation within $\ell_1$-distance $\delta$ overestimates the guaranteed cost by at most $(N-t)\delta B$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1 recursions (13.3.1), (13.3.4), pp. 349-350; Section 13.3.1 'Tractability Issues' (tractable representations of the uncertainty sets), p. 351. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem rows_perturbation {n m N : ℕ} [Nonempty (Fin m)] (M M' : Robust.Model n m N)
    (hD : M'.toData = M.toData) (δ B : ℝ)
    (hrows : ∀ t i a, ∀ q ∈ M'.rows t i a, ∃ p ∈ M.rows t i a, ∑ j, |q j - p j| ≤ δ) :
    ((∀ s j, |Robust.robustValue M s j| ≤ B) →
      ∀ (t : ℕ) (i : Fin n),
        Robust.robustValue M' t i ≤ Robust.robustValue M t i + ((N - t : ℕ) : ℝ) * (δ * B)) ∧
    (∀ u : Robust.Control n m N, (∀ s j, |Robust.policyValue M u s j| ≤ B) →
      ∀ (t : ℕ) (i : Fin n),
        Robust.policyValue M' u t i ≤ Robust.policyValue M u t i + ((N - t : ℕ) : ℝ) * (δ * B)) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
