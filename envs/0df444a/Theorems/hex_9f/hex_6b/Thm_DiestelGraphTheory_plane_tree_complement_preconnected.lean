-- Prove2me | Theorems.hex_9f.hex_6b.Thm_DiestelGraphTheory_plane_tree_complement_preconnected
-- name    : DiestelGraphTheory.plane_tree_complement_preconnected
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-02T22:46:56.487901+00:00
-- url     : https://prove2.me/theorems/9f6b8af3-e390-5ab0-8c29-9e42da2b3e87
-- title:
--   A plane tree has preconnected complement
-- statement:
--   The complement of the point set of a plane graph whose abstract graph is a tree is preconnected in the Euclidean topology.
-- source:
--   R. Diestel, Graph Theory, 6th ed., Springer GTM 173 (2025), https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch4.pdf. Proposition 4.2.4, tree case, formulated in terms of topological preconnectedness.

import Definitions.hex_63.hex_7f.Def_DiestelGraphTheory_PlaneGraph

namespace DiestelGraphTheory

theorem plane_tree_complement_preconnected (G : PlaneGraph) (hG : G.toSimpleGraph.IsTree) :
    IsPreconnected G.pointSetᶜ := by sorry

end DiestelGraphTheory
