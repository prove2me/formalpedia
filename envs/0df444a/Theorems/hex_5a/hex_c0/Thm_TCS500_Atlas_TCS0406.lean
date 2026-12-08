-- Prove2me | Theorems.hex_5a.hex_c0.Thm_TCS500_Atlas_TCS0406
-- name    : TCS500.Atlas.TCS0406
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:17.989489+00:00
-- url     : https://prove2.me/theorems/5ac07772-db33-566c-818a-50f9dfcbd5cc
-- title:
--   Dürer’s conjecture (TCS-0406)
-- statement:
--   For every bounded three-dimensional convex polytope $P\subset\mathbb R^3$ with nonempty interior, is there a connected edge unfolding whose distinct face interiors do not overlap in the plane?
--
--   A convex polytope is the convex hull of a finite set of real points. Its faces here are its maximal two-dimensional facets, and adjacent facets share an entire polytope edge. Choose a spanning tree of the facet adjacency graph. Make separate copies of all facets and glue only the pairs of matching edges selected by that tree, retaining the edge identifications inherited from $P$. An edge unfolding is a map of this glued polygonal surface to $\mathbb R^2$ whose restriction to each copied facet is a Euclidean isometry and whose restrictions agree on glued edges. Require images of the relative interiors of distinct facets to be disjoint. Contacts between boundary points are permitted; cuts may run only along original polytope edges. The glued surface and its image are connected. This is a geometric existence statement with arbitrary real coordinates, not an algorithmic runtime claim.
--
--   Give a complete Lean-checked proof that every convex polytope in the stated domain has a spanning tree of facet adjacencies and compatible planar facet isometries with pairwise disjoint relative interiors, or prove a counterexample in Lean: one such polytope for which every permitted gluing tree and planar realization fails. No algorithmic runtime or stricter boundary-injectivity claim is required.
-- source:
--   TCS-0406, Dürer’s conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0406. The Open Problems Project The Open Problems Project: Edge-Unfolding Convex Polyhedra, Problem 9, convex edge-unfolding formulation. https://topp.openproblem.net/p9. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Polyhedra.lean (Atlas500.B.tcs0406).

import Definitions.hex_85.hex_75.Def_TCS500_B_OracleGeometry

theorem TCS500.Atlas.TCS0406 :
    Atlas500.B.tcs0406 := by sorry
