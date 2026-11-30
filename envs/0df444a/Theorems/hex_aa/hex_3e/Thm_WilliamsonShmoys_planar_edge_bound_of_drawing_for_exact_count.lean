-- Prove2me | Theorems.hex_aa.hex_3e.Thm_WilliamsonShmoys_planar_edge_bound_of_drawing_for_exact_count
-- name    : WilliamsonShmoys.planar_edge_bound_of_drawing_for_exact_count
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T04:28:19.47528+00:00
-- url     : https://prove2.me/theorems/aa3e105f-2cdb-4ae9-a6a0-e3092672660b
-- title:
--   Planar edge bound for the exact edge count theorem
-- statement:
--   A finite simple graph with a crossing-free drawing and at least three vertices has at most 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_edge_bound_of_drawing_for_exact_count
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hCard : 3 ≤ Fintype.card V) :
    H.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by sorry
