-- Prove2me | Theorems.hex_76.hex_a7.Thm_DiestelGraphTheory_plane_delete_nonbridge
-- name    : DiestelGraphTheory.plane_delete_nonbridge
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-02T22:43:08.330606+00:00
-- url     : https://prove2.me/theorems/76a701c1-f6e5-5850-bfb1-95f034a089f0
-- title:
--   A drawn non-bridge can be deleted while preserving connectivity
-- statement:
--   Let a connected plane graph contain a geometric edge whose corresponding abstract edge is not a bridge. Deleting it preserves the vertex set and connectivity, reduces the edge count by one, and removes exactly the interior of the given edge from the drawing.
-- source:
--   R. Diestel, Graph Theory, 6th ed., Springer GTM 173 (2025), https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch4.pdf. Proof of Theorem 4.2.9, pp. 101–102, deletion before counting the merged faces.

import Definitions.hex_63.hex_7f.Def_DiestelGraphTheory_PlaneGraph

namespace DiestelGraphTheory

theorem plane_delete_nonbridge (G : PlaneGraph) (x y : G.V) (e : Set (ℝ × ℝ))
    (he : e ∈ G.E) (hArc : IsArcBetween e x.val y.val)
    (hG : G.toSimpleGraph.Connected) (hNonbridge : ¬ G.toSimpleGraph.IsBridge s(x, y)) :
    ∃ H : PlaneGraph, H.V = G.V ∧ H.E = G.E \ {e} ∧
      H.toSimpleGraph.Connected ∧ Nat.card H.E + 1 = Nat.card G.E ∧
      H.pointSet = G.pointSet \ arcInterior e := by sorry

end DiestelGraphTheory
