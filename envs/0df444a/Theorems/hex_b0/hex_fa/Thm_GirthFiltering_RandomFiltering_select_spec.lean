-- Prove2me | Theorems.hex_b0.hex_fa.Thm_GirthFiltering_RandomFiltering_select_spec
-- name    : GirthFiltering.RandomFiltering.select_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:03:08.192054+00:00
-- url     : https://prove2.me/theorems/b0fa5af9-8dc7-43c9-a557-0ba4612c8916
-- title:
--   Linear-time median-of-medians selection is correct
-- statement:
--   Let $x_0,\dots,x_{n-1}$ be a finite list of extended reals and $0\le k<n$. The charged routine `select` (deterministic median of medians with groups of five and a three-way partition) returns a $k$-th order statistic $v$ (zero-based, ascending), that is,
--   $$v\in\{x_0,\dots,x_{n-1}\},\qquad \#\{j: x_j<v\}\le k<\#\{j:x_j\le v\},$$
--   and its charged cost is at most $C(n+1)$, where $C>0$ is one absolute constant independent of the list and of $k$. Moreover, for every list and every index, running `select` from any initial counter value adds exactly its own cost (the program never reads its counter).
--
--   This is the linear-time selection used twice in the estimator: for medians inside Algorithm 2 and for the $r$-th largest threshold in Algorithm 1.
-- source:
--   Yablon, Approximating the Girth of an Undirected, Weighted Graph for Larger Approximation Factors (STOC 2027 submission #59), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/59.pdf, Algorithm 1 line 13 ("linear-time selection", citing Blum-Floyd-Pratt-Rivest-Tarjan) and Section 3.2, p. 7

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
open scoped ENNReal

namespace GirthFiltering.RandomFiltering

theorem select_spec :
    ∃ C : ℝ, 0 < C ∧
      (∀ (xs : List EReal) (k : ℕ), CostAdditive (select xs k)) ∧
      ∀ (xs : List EReal) (k : ℕ), k < xs.length →
        IsOrderStatistic xs k (runCharged (select xs k)).1 ∧
        ((runCharged (select xs k)).2 : ℝ) ≤ C * (xs.length + 1 : ℕ) := by sorry

end GirthFiltering.RandomFiltering
