-- Prove2me | Theorems.hex_56.hex_02.Thm_WilliamsonShmoys_planar_drawing_supergraph_edge_bound_6c2b7c10
-- name    : WilliamsonShmoys.planar_drawing_supergraph_edge_bound_6c2b7c10
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T18:58:32.376781+00:00
-- url     : https://prove2.me/theorems/56026657-cacd-4cfb-bbbf-79fafccb7b1f
-- title:
--   A drawable supergraph reaches the planar edge bound
-- statement:
--   Every drawable simple graph on at least three finite ordered vertices has a drawable supergraph on the same vertex set with at least `3|V|−6` edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_supergraph_edge_bound_6c2b7c10
    {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hNdraw : WilliamsonShmoys.HasPlanarDrawingOn N) :
    ∃ P : SimpleGraph V,
      N ≤ P ∧
      WilliamsonShmoys.HasPlanarDrawingOn P ∧
      3 * Fintype.card V - 6 ≤ P.edgeSet.ncard := by sorry
