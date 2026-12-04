-- Prove2me | Theorems.hex_56.hex_bc.Thm_LefebvreLemmas_graph_triangle_free_neighborhood_indep
-- name    : LefebvreLemmas.graph_triangle_free_neighborhood_indep
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:45.209726+00:00
-- url     : https://prove2.me/theorems/56bce0fd-9eb7-53bc-a8c0-972f406a2e02
-- title:
--   Triangle free neighborhood indep
-- statement:
--   Let $G$ be a triangle-free finite simple graph. Then for every vertex $v$ the neighbourhood $N(v)$ is an independent set; consequently $G$ has an independent set of size $\Delta(G)$, i.e. $\alpha(G) \ge \Delta(G)$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Neighbourhoods in a triangle-free graph are independent.** In a triangle-free finite simple
graph every neighbourhood `N(v)` is an independent set; hence the graph has an independent set of
size `Δ(G)`, i.e. `α(G) ≥ Δ(G)`. -/
theorem graph_triangle_free_neighborhood_indep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) (v : V) :
    G.IsIndepSet (G.neighborFinset v : Set V) ∧
      ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = G.maxDegree := by
  sorry

end LefebvreLemmas
