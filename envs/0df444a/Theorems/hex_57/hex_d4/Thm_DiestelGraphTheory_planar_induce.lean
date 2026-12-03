-- Prove2me | Theorems.hex_57.hex_d4.Thm_DiestelGraphTheory_planar_induce
-- name    : DiestelGraphTheory.planar_induce
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-02T23:11:34.710787+00:00
-- url     : https://prove2.me/theorems/57d47446-0f20-5a7a-ba3a-918b349443ea
-- title:
--   Inducing a subgraph preserves planarity
-- statement:
--   The graph induced on any subset of vertices of a planar graph is planar. Restrict its drawing to those vertices and the edges between them.
-- source:
--   R. Diestel, Graph Theory, 6th ed. (2025), https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch4.pdf. Section 4.4, closure of planarity under taking subgraphs.

import Definitions.hex_63.hex_7f.Def_DiestelGraphTheory_PlaneGraph

namespace DiestelGraphTheory

theorem planar_induce {V : Type*} (G : SimpleGraph V) (hG : IsPlanar G) (s : Set V) :
    IsPlanar (G.induce s) := by sorry

end DiestelGraphTheory
