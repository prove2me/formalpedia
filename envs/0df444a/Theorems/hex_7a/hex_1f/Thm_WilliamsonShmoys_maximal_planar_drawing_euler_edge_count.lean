-- Prove2me | Theorems.hex_7a.hex_1f.Thm_WilliamsonShmoys_maximal_planar_drawing_euler_edge_count
-- name    : WilliamsonShmoys.maximal_planar_drawing_euler_edge_count
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T00:37:50.197919+00:00
-- url     : https://prove2.me/theorems/7a1fb392-303e-4aef-8cb4-4a01ade88cea
-- title:
--   Euler edge count for a maximal planar drawing
-- statement:
--   A maximal planar graph on at least three vertices has exactly 3|V| − 6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

theorem WilliamsonShmoys.maximal_planar_drawing_euler_edge_count
    {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V)
    (hV : 3 <= Fintype.card V)
    (hN : WilliamsonShmoys.HasPlanarDrawingOn N)
    (hMax : ∀ K : SimpleGraph V,
      N ≤ K → WilliamsonShmoys.HasPlanarDrawingOn K → K = N) :
    N.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
