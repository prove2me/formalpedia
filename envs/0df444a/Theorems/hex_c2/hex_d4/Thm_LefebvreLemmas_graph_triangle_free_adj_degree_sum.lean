-- Prove2me | Theorems.hex_c2.hex_d4.Thm_LefebvreLemmas_graph_triangle_free_adj_degree_sum
-- name    : LefebvreLemmas.graph_triangle_free_adj_degree_sum
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:43.286482+00:00
-- url     : https://prove2.me/theorems/c2d44afa-eb71-5143-ba5c-94742f33972b
-- title:
--   Triangle free adj degree sum
-- statement:
--   Let $G$ be a triangle-free finite simple graph on $n$ vertices. For every edge $uv$ of $G$, $\deg(u) + \deg(v) \le n$.
--
--   (The neighbourhoods $N(u)$ and $N(v)$ are disjoint, since a common neighbour would close a triangle.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (the key step d(u)+d(v) <= n of the double-counting proof of Mantel's theorem)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Adjacent degrees in a triangle-free graph.** In a triangle-free finite simple graph on `n`
vertices, the endpoints of every edge `uv` satisfy `deg u + deg v ≤ n` (their neighbourhoods are
disjoint). This is the key step of the classical proof of Mantel's theorem. -/
theorem graph_triangle_free_adj_degree_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    G.degree u + G.degree v ≤ Fintype.card V := by
  sorry

end LefebvreLemmas
