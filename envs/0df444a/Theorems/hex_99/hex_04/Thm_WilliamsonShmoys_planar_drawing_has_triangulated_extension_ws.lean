-- Prove2me | Theorems.hex_99.hex_04.Thm_WilliamsonShmoys_planar_drawing_has_triangulated_extension_ws
-- name    : WilliamsonShmoys.planar_drawing_has_triangulated_extension_ws
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T12:20:28.763+00:00
-- url     : https://prove2.me/theorems/99043973-8668-4c90-b684-faf0bf1a01d1
-- title:
--   Planar drawing extends to a triangulated graph
-- statement:
--   Every drawable finite simple graph on at least three vertices has a drawable supergraph on the same vertex type whose number of edges is exactly three times the number of vertices minus six.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_drawing_has_triangulated_extension_ws {V : Type} [Fintype V] [LinearOrder V] (L : SimpleGraph V) (hL : WilliamsonShmoys.HasPlanarDrawingOn L) (hcard : 3 ≤ Fintype.card V) : ∃ M : SimpleGraph V, L ≤ M ∧ WilliamsonShmoys.HasPlanarDrawingOn M ∧ 3 * Fintype.card V = M.edgeSet.ncard + 6 := by sorry
