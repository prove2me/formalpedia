-- Prove2me | Theorems.hex_6d.hex_e6.Thm_WilliamsonShmoys_drawable_graph_has_triangulating_supergraph_maximal_edge_count
-- name    : WilliamsonShmoys.drawable_graph_has_triangulating_supergraph_maximal_edge_count
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T15:18:42.984325+00:00
-- url     : https://prove2.me/theorems/6de63aba-c2d3-4f4c-87ac-831ab7a47d09
-- title:
--   Edge count of a maximal drawable graph for triangulation
-- statement:
--   Every inclusion-maximal drawable simple graph on a finite ordered vertex type with at least three vertices has exactly 3|V|−6 edges. Prove this using Euler’s formula and the fact that maximality forces each face of a planar embedding to be triangular; the size hypothesis includes the three-vertex case and excludes smaller exceptions.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.drawable_graph_has_triangulating_supergraph_maximal_edge_count
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hV : 3 <= Fintype.card V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hmax : ∀ L : SimpleGraph V, K ≤ L →
      WilliamsonShmoys.HasPlanarDrawingOn L → L = K) :
    K.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
