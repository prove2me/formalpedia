-- Prove2me | Theorems.hex_b6.hex_32.Thm_LefebvreLemmas_graph_matching_card_le_vertex_cover
-- name    : LefebvreLemmas.graph_matching_card_le_vertex_cover
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:42.73508+00:00
-- url     : https://prove2.me/theorems/b6326dc5-cfe6-54c2-8001-5de726e753e5
-- title:
--   Matching card le vertex cover
-- statement:
--   Let $G$ be a simple graph, $M$ a finite matching of $G$ (a set of edges, no two sharing an endpoint) and $C$ a finite vertex cover of $G$. Then $|M| \le |C|$. Hence $\nu(G) \le \tau(G)$ (the easy direction of Kőnig's theorem, valid in every graph).
--
--   (Each edge of $M$ contains a vertex of $C$, and no vertex lies on two edges of $M$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (weak duality nu(G) <= tau(G), the easy half of Konig's theorem). Related platform result: OAI.SeymourSecondNeighborhood.Bipartite.matching_card_le_cover_card (bipartite relation setting).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Weak duality for matchings and vertex covers (`ν ≤ τ`).** Let `M` be a matching of a simple
graph `G` (a set of edges, no two sharing a vertex) and `C` a vertex cover (every edge has an
endpoint in `C`). Then `|M| ≤ |C|`. -/
theorem graph_matching_card_le_vertex_cover {V : Type*} (G : SimpleGraph V)
    {M : Finset (Sym2 V)} {C : Finset V}
    (hM : ∀ e ∈ M, e ∈ G.edgeSet)
    (hdisj : ∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ e → v ∈ f → e = f)
    (hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) :
    M.card ≤ C.card := by
  sorry

end LefebvreLemmas
