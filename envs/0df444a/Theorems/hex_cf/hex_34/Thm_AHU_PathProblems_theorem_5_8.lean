-- Prove2me | Theorems.hex_cf.hex_34.Thm_AHU_PathProblems_theorem_5_8
-- name    : AHU.PathProblems.theorem_5_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:25.473488+00:00
-- url     : https://prove2.me/theorems/cf34c2f9-c97b-5eb4-8cbf-ae681774155c
-- title:
--   Theorem 5.8 — Dijkstra's algorithm computes single-source shortest-path costs in $O(n^2)$ time
-- statement:
--   There is a constant $C$ such that the following holds for every directed graph $G=(V,E)$ on $n=\|V\|$ vertices, every source $v_0\in V$ and every labeling $l$ such that:
--   * $l(u,v)$ is a nonnegative real for each edge $(u,v)\in E$;
--   * $l(u,v)=+\infty$ when $u\ne v$ and $(u,v)\notin E$;
--   * $l(v,v)=0$.
--
--   For all such inputs:
--   * the loop of lines 4–8 of Algorithm 5.6 can be run until $S=V$;
--   * every such run, whichever minimizer line 5 chooses, ends with $D[v]$ equal to the cost of a shortest path from $v_0$ to $v$, for every $v$. That cost is the minimum, attained, over all paths of $E$ from $v_0$ to $v$ of the sum of their edge labels, and $+\infty$ when there is no path;
--   * the total time of every such run (lines 1–3 and the loop) is at most $C\,n^2$.
--
--   Differences from the source:
--   - encoding: nonnegative reals with +∞ (MIN, +) → ℝ≥0∞; reason: Lean's type of [0, +∞]; same values and operations
--   - reading: the cost of the shortest path from v₀ to each vertex (Output: the minimum over all paths P from v₀ to v of the sum of the labels of the edges of P) → IsShortestPathCost: an attained minimum over the paths of E, or +∞ when no path exists; reason: the minimum over an empty set of paths is undefined in the book; +∞ is what the algorithm computes and the convention of §5.6
--   - reading: requires O(n²) time → explicit step count (one per statement of lines 1, 2, per vertex for line 3, |V − S| for line 5, 1 for line 6, |V − S| for lines 7–8), bounded by C · n² with ∃ C uniform over all inputs; reason: the proof's accounting (p. 208)
--   - encoding: choose a vertex w in V − S such that D[w] is a minimum → relational run DLoop allowing every minimizer; existence of a terminating run plus correctness of every terminating run; reason: the book leaves the choice open
--   - encoding: directed graph G = (V, E), function l from edges → V a Fintype, E : V → V → Prop, l : V → V → ℝ≥0∞ with the three hypotheses on l; reason: the book's input convention for l on non-edges and on the diagonal
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 5.8, p. 208

import Mathlib
import Definitions.hex_0c.hex_4c.Def_AHU_PathProblems_DiPath
import Definitions.hex_cf.hex_44.Def_AHU_PathProblems_Algorithm56

namespace AHU.PathProblems

open scoped ENNReal

/-- **Theorem 5.8 (AHU 1974, p. 208).** Algorithm 5.6 computes the cost of the shortest path
from `v₀` to each vertex and requires `O(n²)` time.

There is one constant `C` such that for every directed graph `G = (V, E)` on `n = ‖V‖` vertices,
every source `v₀` and every labeling `l` with nonnegative real labels on edges, `l(u, v) = +∞` for
`u ≠ v` with `(u, v) ∉ E` and `l(v, v) = 0`: the loop of lines 4–8 can be run to termination, and
every run, whatever minimizer line 5 chooses, ends with `D[v]` equal to the cost of a shortest
path from `v₀` to `v` (`+∞` when there is none) for every `v`, at total time at most `C · n²`. -/
theorem theorem_5_8 : ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop)
    (l : V → V → ℝ≥0∞) (v₀ : V),
    (∀ u v, E u v → l u v ≠ ⊤) → (∀ u v, u ≠ v → ¬ E u v → l u v = ⊤) → (∀ v, l v v = 0) →
      (∃ t s, DLoop l (dInit l v₀) t s) ∧
      ∀ t s, DLoop l (dInit l v₀) t s →
        (∀ v, IsShortestPathCost E l v₀ v (s.D v)) ∧
        dInitCost V + t ≤ C * Fintype.card V ^ 2 := by sorry

end AHU.PathProblems
