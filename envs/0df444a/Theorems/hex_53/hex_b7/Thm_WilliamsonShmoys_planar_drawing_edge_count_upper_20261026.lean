-- Prove2me | Theorems.hex_53.hex_b7.Thm_WilliamsonShmoys_planar_drawing_edge_count_upper_20261026
-- name    : WilliamsonShmoys.planar_drawing_edge_count_upper_20261026
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T12:00:59.042185+00:00
-- url     : https://prove2.me/theorems/53b770ed-07ae-4920-a986-aa0cb1ed3d62
-- title:
--   Euler upper bound for a planar drawing
-- statement:
--   A graph with the specified crossing-free drawing and at least three vertices has at most three times its vertex count minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

theorem WilliamsonShmoys.planar_drawing_edge_count_upper_20261026
    {V : Type} [Fintype V] [LinearOrder V]
    (P : SimpleGraph V)
    (hP : WilliamsonShmoys.HasPlanarDrawingOn P)
    (hV : 3 ≤ Fintype.card V) :
    P.edgeSet.ncard ≤ 3 * Fintype.card V - 6 := by sorry
