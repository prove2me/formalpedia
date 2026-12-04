-- Prove2me | Theorems.hex_4b.hex_98.Thm_LefebvreLemmas_graph_diameter_two_of_half_min_degree
-- name    : LefebvreLemmas.graph_diameter_two_of_half_min_degree
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:28:47.163461+00:00
-- url     : https://prove2.me/theorems/4b98de12-c6e6-53a9-bc74-cbd8f08ee1a1
-- title:
--   Diameter two of half min degree
-- statement:
--   Let $G$ be a finite simple graph on $n \ge 1$ vertices with minimum degree $\delta(G) \ge \frac{n-1}{2}$. Then $G$ is connected and has diameter at most $2$: any two distinct vertices are adjacent or have a common neighbour.
--
--   The bound is sharp: the disjoint union of two copies of $K_m$ has $n = 2m$ and $\delta = m - 1 = \frac{n-2}{2}$, and is disconnected.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (standard exercise in introductory graph theory)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Minimum degree at least `(n - 1)/2` forces diameter at most two.** If every vertex of a
finite simple graph on `n ≥ 1` vertices has degree at least `(n - 1)/2`, the graph is connected and
any two distinct vertices are adjacent or have a common neighbour. The bound is sharp: two disjoint
copies of `K_m` have minimum degree `(n - 2)/2` and are disconnected. -/
theorem graph_diameter_two_of_half_min_degree {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : ∀ v, Fintype.card V ≤ 2 * G.degree v + 1) :
    G.Connected ∧ ∀ u v : V, u ≠ v → G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v := by
  sorry

end LefebvreLemmas
