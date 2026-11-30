-- Prove2me | Theorems.hex_89.hex_19.Thm_WilliamsonShmoys_edge_maximal_planar_edge_count_v2
-- name    : WilliamsonShmoys.edge_maximal_planar_edge_count_v2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T19:26:06.221889+00:00
-- url     : https://prove2.me/theorems/8919503f-fe90-4389-a6ab-114012c264b0
-- title:
--   Edge count of an edge-maximal drawable graph
-- statement:
--   A drawable simple graph on at least three vertices that is maximal among drawable supergraphs has exactly 3|V|−6 edges. The standard proof establishes connectedness and triangular faces for a maximal planar embedding, then applies Euler’s formula.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.edge_maximal_planar_edge_count_v2
    {V : Type} [Fintype V] [LinearOrder V]
    (Q : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hQdraw : WilliamsonShmoys.HasPlanarDrawingOn Q)
    (hmax : ∀ R : SimpleGraph V,
      Q ≤ R → WilliamsonShmoys.HasPlanarDrawingOn R → R = Q) :
    Q.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
