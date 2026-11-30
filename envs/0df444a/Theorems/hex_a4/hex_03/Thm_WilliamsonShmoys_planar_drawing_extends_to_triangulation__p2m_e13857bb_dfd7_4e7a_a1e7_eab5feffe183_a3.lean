-- Prove2me | Theorems.hex_a4.hex_03.Thm_WilliamsonShmoys_planar_drawing_extends_to_triangulation__p2m_e13857bb_dfd7_4e7a_a1e7_eab5feffe183_a3
-- name    : WilliamsonShmoys.planar_drawing_extends_to_triangulation__p2m_e13857bb_dfd7_4e7a_a1e7_eab5feffe183_a3
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T06:45:54.860787+00:00
-- url     : https://prove2.me/theorems/a40304d1-03ef-470a-a877-21a5de02f724
-- title:
--   Extend a planar drawing to a triangulation
-- statement:
--   A crossing-free drawing of a simple graph on at least three vertices extends on the same vertex set to a crossing-free supergraph with exactly 3|V|−6 edges. The child carries a decidable adjacency instance for the supergraph so its edge finset is well-formed.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

open WilliamsonShmoys
set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_extends_to_triangulation__p2m_e13857bb_dfd7_4e7a_a1e7_eab5feffe183_a3 {V : Type} [Fintype V] [LinearOrder V] (L : SimpleGraph V) [DecidableRel L.Adj] (hL : HasPlanarDrawingOn L) (hcard : 3 ≤ Fintype.card V) : ∃ H : SimpleGraph V, ∃ (dH : DecidableRel H.Adj), (letI : DecidableRel H.Adj := dH; L.edgeFinset ⊆ H.edgeFinset ∧ HasPlanarDrawingOn H ∧ H.edgeFinset.card + 6 = 3 * Fintype.card V) := by sorry
