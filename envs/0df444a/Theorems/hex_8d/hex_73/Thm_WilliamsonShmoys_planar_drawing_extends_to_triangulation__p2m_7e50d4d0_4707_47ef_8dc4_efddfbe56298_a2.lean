-- Prove2me | Theorems.hex_8d.hex_73.Thm_WilliamsonShmoys_planar_drawing_extends_to_triangulation__p2m_7e50d4d0_4707_47ef_8dc4_efddfbe56298_a2
-- name    : WilliamsonShmoys.planar_drawing_extends_to_triangulation__p2m_7e50d4d0_4707_47ef_8dc4_efddfbe56298_a2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T02:11:51.228318+00:00
-- url     : https://prove2.me/theorems/8d73f0a0-67f2-41e8-b5af-ed14b8bbe530
-- title:
--   Extension of a drawable graph to the maximal planar edge count
-- statement:
--   Every drawable simple graph on a finite linearly ordered vertex type with at least three vertices is a subgraph of a drawable graph on the same vertices whose edge count is three times the number of vertices minus six.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
open WilliamsonShmoys
set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_extends_to_triangulation__p2m_7e50d4d0_4707_47ef_8dc4_efddfbe56298_a2 {V : Type} [Fintype V] [LinearOrder V] (K : SimpleGraph V) (hK : HasPlanarDrawingOn K) (hcard : 3 ≤ Fintype.card V) : ∃ L : SimpleGraph V, K ≤ L ∧ HasPlanarDrawingOn L ∧ (letI : DecidableRel L.Adj := Classical.decRel L.Adj; L.edgeFinset.card + 6 = 3 * Fintype.card V) := by sorry
