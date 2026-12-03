-- Prove2me | Theorems.hex_b7.hex_fe.Thm_DiestelGraphTheory_plane_tree_one_face
-- name    : DiestelGraphTheory.plane_tree_one_face
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-02T22:34:53.116872+00:00
-- url     : https://prove2.me/theorems/b7fea8cc-ca3b-5881-9517-570ceb24bf43
-- title:
--   A plane tree has exactly one face
-- statement:
--   Let $G$ be a plane graph whose abstract graph is a tree. Then the complement of its drawing has exactly one region.
-- source:
--   R. Diestel, Graph Theory, 6th ed., Springer GTM 173 (2025), https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch4.pdf. Proposition 4.2.4, p. 99, restricted to trees.

import Definitions.hex_63.hex_7f.Def_DiestelGraphTheory_PlaneGraph

namespace DiestelGraphTheory

theorem plane_tree_one_face (G : PlaneGraph) (hT : G.toSimpleGraph.IsTree) :
    Nat.card G.faces = 1 := by sorry

end DiestelGraphTheory
