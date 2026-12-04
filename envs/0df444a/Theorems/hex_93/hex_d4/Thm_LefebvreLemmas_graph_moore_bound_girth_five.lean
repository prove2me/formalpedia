-- Prove2me | Theorems.hex_93.hex_d4.Thm_LefebvreLemmas_graph_moore_bound_girth_five
-- name    : LefebvreLemmas.graph_moore_bound_girth_five
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:42.303722+00:00
-- url     : https://prove2.me/theorems/93d4b8da-b384-55cf-946e-36279df95e4d
-- title:
--   Moore bound girth five
-- statement:
--   Let $G$ be a finite simple graph on $n$ vertices containing no triangle and no $4$-cycle (any two distinct vertices have at most one common neighbour), e.g. a graph of girth at least $5$. Then for every vertex $v$,
--   $$1 + \sum_{w \sim v} \deg(w) \le n,$$
--   and consequently, if $\delta(G) \ge \delta$, then $n \ge \delta^2 + 1$ (the Moore bound for girth $5$).
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   A. J. Hoffman and R. R. Singleton, On Moore graphs with diameters 2 and 3, IBM J. Res. Develop. 4 (1960), 497-504 (the counting bound n >= d^2 + 1 for girth 5); stated here in the folklore minimum-degree form.

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Moore bound for girth five.** Let `G` be a finite simple graph with no triangle and no
4-cycle (any two distinct vertices have at most one common neighbour). Then for every vertex `v`,
`1 + ∑_{w ∼ v} deg w ≤ n`; consequently, if every degree is at least `δ`, then `n ≥ δ² + 1`. -/
theorem graph_moore_bound_girth_five {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h3 : G.CliqueFree 3)
    (h4 : ∀ u w, u ≠ w → (G.neighborFinset u ∩ G.neighborFinset w).card ≤ 1) (v : V) :
    1 + ∑ w ∈ G.neighborFinset v, G.degree w ≤ Fintype.card V ∧
      ∀ δ, (∀ x, δ ≤ G.degree x) → δ ^ 2 + 1 ≤ Fintype.card V := by
  sorry

end LefebvreLemmas
