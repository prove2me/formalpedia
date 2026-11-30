-- Prove2me | Theorems.hex_82.hex_7c.Thm_WilliamsonShmoys_planar_drawing_extends_to_edge_maximal__p2m_a40304d1_03ef_470a_a877_21a5de02f724_a1
-- name    : WilliamsonShmoys.planar_drawing_extends_to_edge_maximal__p2m_a40304d1_03ef_470a_a877_21a5de02f724_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T06:50:28.881061+00:00
-- url     : https://prove2.me/theorems/827ca239-4f02-4972-bc30-3603c6ba3647
-- title:
--   Extend a planar drawing to an edge-maximal planar supergraph
-- statement:
--   Every graph with a crossing-free drawing on a finite ordered vertex set has a planar supergraph on the same vertices that is maximal among planar supergraphs.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
open WilliamsonShmoys
set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_extends_to_edge_maximal__p2m_a40304d1_03ef_470a_a877_21a5de02f724_a1 {V : Type} [Fintype V] [LinearOrder V] (L : SimpleGraph V) [DecidableRel L.Adj] (hL : HasPlanarDrawingOn L) (hcard : 3 ≤ Fintype.card V) : ∃ H : SimpleGraph V, ∃ (dH : DecidableRel H.Adj), (letI : DecidableRel H.Adj := dH; L.edgeFinset ⊆ H.edgeFinset ∧ HasPlanarDrawingOn H ∧ (∀ K : SimpleGraph V, (∀ u v, H.Adj u v → K.Adj u v) → HasPlanarDrawingOn K → ∀ u v, K.Adj u v → H.Adj u v)) := by sorry
