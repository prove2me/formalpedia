-- Prove2me | Theorems.hex_9d.hex_e9.Thm_WilliamsonShmoys_maximal_planar_drawing_edge_bound_repair_cffe1994_9450_4d5a_8cf0_7263df183181
-- name    : WilliamsonShmoys.maximal_planar_drawing_edge_bound_repair_cffe1994_9450_4d5a_8cf0_7263df183181
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T00:20:10.778997+00:00
-- url     : https://prove2.me/theorems/9de97613-e416-4100-8736-cc09575f7281
-- title:
--   Edge lower bound for a maximal planar drawing
-- statement:
--   An inclusion-maximal graph on a finite linearly ordered vertex type with at least three vertices and a drawing satisfying `HasPlanarDrawingOn` has at least 3|V| − 6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_drawing_edge_bound_repair_cffe1994_9450_4d5a_8cf0_7263df183181
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V)
    (hV : 3 <= Fintype.card V)
    (hM : WilliamsonShmoys.HasPlanarDrawingOn M)
    (hmax : forall N : SimpleGraph V,
      M <= N ->
      WilliamsonShmoys.HasPlanarDrawingOn N ->
      N = M) :
    3 * Fintype.card V - 6 <= M.edgeSet.ncard := by sorry
