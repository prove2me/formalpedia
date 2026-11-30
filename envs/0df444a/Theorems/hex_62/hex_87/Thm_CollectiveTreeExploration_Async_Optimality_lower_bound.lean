-- Prove2me | Theorems.hex_62.hex_87.Thm_CollectiveTreeExploration_Async_Optimality_lower_bound
-- name    : CollectiveTreeExploration.Async.Optimality.lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:51:14.62344+00:00
-- url     : https://prove2.me/theorems/6287b284-3446-5cbd-8c3c-c405dd9b062e
-- title:
--   Optimality of $O(\log^2 k)$ normalized regret for asynchronous collective tree exploration
-- statement:
--   This is the optimality clause of Theorem 1.1 of Cosson–Massoulié, *Polylogarithmic Collective Tree Exploration*.
--
--   For a deterministic online asynchronous exploration algorithm $A$ for $k$ agents, write $M(A,T,\sigma)$ for the number of moves it needs to visit every vertex of the rooted tree $T$ under the activation sequence $\sigma$ (with $M=\infty$ if it never completes), and let its normalized regret be
--
--   $$r(A)=\inf\{r\ge 0:\ M(A,T,\sigma)\le 2n+r\,k\,D\ \text{for every tree }T\text{ and every }\sigma\},$$
--
--   where $n$ is the number of vertices of $T$ and $D$ its depth.
--
--   There are a constant $c>0$ and an integer $k_0$ such that for every $k\ge k_0$ and every legal algorithm $A$ for $k$ agents,
--
--   $$r(A)\ \ge\ c\,\log^2 k .$$
--
--   The paper attributes this lower bound to [CM25, Theorem 3.2], which reduces width-$w$ fractional layered tree traversal to asynchronous collective tree exploration and invokes the $\Omega(w^2)$ lower bound of Bubeck–Coester–Rabani (STOC 2023).
--
--   **Formalization Note** The regret is an extended nonnegative real (`normalizedRegret`, defined in the exploration definitions file), and the bound is stated with `ENNReal.ofReal`.
-- source:
--   Cosson–Massoulié, Polylogarithmic Collective Tree Exploration, STOC 2027 submission #263, p.2, Theorem 1.1 (optimality clause); Cosson–Massoulié, Asynchronous Collective Tree Exploration, arXiv:2507.15658, Theorem 3.2 and Section 5

import Mathlib
import Definitions.hex_6a.hex_9d.Def_CollectiveTreeExploration_Async_Exploration

namespace CollectiveTreeExploration.Async.Optimality

open scoped BigOperators ENNReal
open CollectiveTreeExploration.Async

/-- Optimality clause of Theorem 1.1 (Cosson–Massoulié, p.2), via [CM25, Theorem 3.2]: for some
`c > 0` and all large `k`, every legal deterministic asynchronous exploration algorithm for `k`
agents has normalized regret at least `c log² k`. -/
theorem lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ A : ExplorationAlgorithm k, LegalExploration A →
      ENNReal.ofReal (c * Real.log k ^ 2) ≤ normalizedRegret A := by sorry

end CollectiveTreeExploration.Async.Optimality
