-- Prove2me | Theorems.hex_b4.hex_38.Thm_DiestelGraphTheory_plane_abstract_edge_count
-- name    : DiestelGraphTheory.plane_abstract_edge_count
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-02T23:11:34.421969+00:00
-- url     : https://prove2.me/theorems/b4387089-a152-5c3c-b215-a49a41f9e3ae
-- title:
--   Geometric and abstract edges have the same cardinality
-- statement:
--   In a plane graph, sending each embedded edge to its unordered pair of endpoints gives the same number of edges in the drawing and in the abstract simple graph.
-- source:
--   R. Diestel, Graph Theory, 6th ed. (2025), https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch4.pdf. Section 4.2, correspondence between a plane graph and its abstract graph.

import Definitions.hex_63.hex_7f.Def_DiestelGraphTheory_PlaneGraph

namespace DiestelGraphTheory

theorem plane_abstract_edge_count (G : PlaneGraph) :
    Nat.card G.E = Nat.card G.toSimpleGraph.edgeSet := by sorry

end DiestelGraphTheory
