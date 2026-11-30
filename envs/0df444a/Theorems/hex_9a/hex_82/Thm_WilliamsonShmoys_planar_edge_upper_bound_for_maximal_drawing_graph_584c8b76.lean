-- Prove2me | Theorems.hex_9a.hex_82.Thm_WilliamsonShmoys_planar_edge_upper_bound_for_maximal_drawing_graph_584c8b76
-- name    : WilliamsonShmoys.planar_edge_upper_bound_for_maximal_drawing_graph_584c8b76
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T00:51:07.097164+00:00
-- url     : https://prove2.me/theorems/9a82a517-7edb-4e04-8e8f-c0db317c8e29
-- title:
--   Planar graph edge upper bound for a supplied drawing
-- statement:
--   A finite simple graph with the supplied planar drawing and at least three vertices has at most 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_edge_upper_bound_for_maximal_drawing_graph_584c8b76
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hDraw : WilliamsonShmoys.HasPlanarDrawingOn M) :
    M.edgeSet.ncard ≤ 3 * Fintype.card V - 6 := by sorry
