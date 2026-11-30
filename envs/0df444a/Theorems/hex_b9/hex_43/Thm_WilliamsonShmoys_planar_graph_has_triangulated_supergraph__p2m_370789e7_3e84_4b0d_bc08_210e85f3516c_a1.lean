-- Prove2me | Theorems.hex_b9.hex_43.Thm_WilliamsonShmoys_planar_graph_has_triangulated_supergraph__p2m_370789e7_3e84_4b0d_bc08_210e85f3516c_a1
-- name    : WilliamsonShmoys.planar_graph_has_triangulated_supergraph__p2m_370789e7_3e84_4b0d_bc08_210e85f3516c_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T23:36:46.558657+00:00
-- url     : https://prove2.me/theorems/b9438800-deb6-4b0a-aabe-23abb7aa4f9e
-- title:
--   A drawable graph extends to a triangulation on the same vertices
-- statement:
--   Every drawable simple graph on at least three vertices has a drawable supergraph on the same vertex set with exactly three times the number of vertices minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
set_option autoImplicit false
open WilliamsonShmoys

theorem WilliamsonShmoys.planar_graph_has_triangulated_supergraph__p2m_370789e7_3e84_4b0d_bc08_210e85f3516c_a1 {V : Type} [Fintype V] [LinearOrder V] (L : SimpleGraph V) (hL : HasPlanarDrawingOn L) (hV : 3 ≤ Fintype.card V) : ∃ M : SimpleGraph V, L ≤ M ∧ HasPlanarDrawingOn M ∧ M.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
