-- Prove2me | Theorems.hex_5e.hex_e2.Thm_WilliamsonShmoys_edge_count_of_maximal_planar_drawing_repair_d02dec5c
-- name    : WilliamsonShmoys.edge_count_of_maximal_planar_drawing_repair_d02dec5c
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T01:05:17.232881+00:00
-- url     : https://prove2.me/theorems/5ee2c9cc-44d4-42f8-b537-816dbb80207a
-- title:
--   Edge count of a maximal drawable graph
-- statement:
--   A drawable graph maximal among drawable supergraphs on the same finite vertex set, with at least three vertices, has exactly `3 * |V| - 6` edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.edge_count_of_maximal_planar_drawing_repair_d02dec5c
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hKplanar : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hV : 3 <= Fintype.card V)
    (hKmax : forall L : SimpleGraph V, K <= L ->
      WilliamsonShmoys.HasPlanarDrawingOn L -> L = K) :
    K.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
