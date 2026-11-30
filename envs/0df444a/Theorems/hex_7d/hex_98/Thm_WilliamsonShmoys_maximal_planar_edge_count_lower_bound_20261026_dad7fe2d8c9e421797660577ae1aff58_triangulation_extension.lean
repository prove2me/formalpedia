-- Prove2me | Theorems.hex_7d.hex_98.Thm_WilliamsonShmoys_maximal_planar_edge_count_lower_bound_20261026_dad7fe2d8c9e421797660577ae1aff58_triangulation_extension
-- name    : WilliamsonShmoys.maximal_planar_edge_count_lower_bound_20261026_dad7fe2d8c9e421797660577ae1aff58_triangulation_extension
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T02:35:24.207231+00:00
-- url     : https://prove2.me/theorems/7d9858c1-c3ca-42d2-91cd-fbaf58ccab95
-- title:
--   Planar extension to a triangulation with exact edge count
-- statement:
--   Every finite planar graph on at least three vertices has a planar supergraph on the same vertex set whose edge count is exactly three times the number of vertices minus six.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_edge_count_lower_bound_20261026_dad7fe2d8c9e421797660577ae1aff58_triangulation_extension
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hV : 3 <= Fintype.card V) :
    ∃ K' : SimpleGraph V,
      K ≤ K' ∧ WilliamsonShmoys.HasPlanarDrawingOn K' ∧
        3 * Fintype.card V = K'.edgeSet.ncard + 6 := by sorry
