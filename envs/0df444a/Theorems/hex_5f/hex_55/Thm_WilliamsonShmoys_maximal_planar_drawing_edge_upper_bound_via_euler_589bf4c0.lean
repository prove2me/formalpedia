-- Prove2me | Theorems.hex_5f.hex_55.Thm_WilliamsonShmoys_maximal_planar_drawing_edge_upper_bound_via_euler_589bf4c0
-- name    : WilliamsonShmoys.maximal_planar_drawing_edge_upper_bound_via_euler_589bf4c0
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T09:48:33.191662+00:00
-- url     : https://prove2.me/theorems/5f55bcbd-df52-4c32-8bc6-b0ba88064811
-- title:
--   Euler bound for edges in a planar drawing
-- statement:
--   A drawable simple graph on at least three vertices has at most 3|V| − 6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_drawing_edge_upper_bound_via_euler_589bf4c0
    {V : Type} [Fintype V] [LinearOrder V]
    (L : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hL : WilliamsonShmoys.HasPlanarDrawingOn L) :
    L.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by sorry
