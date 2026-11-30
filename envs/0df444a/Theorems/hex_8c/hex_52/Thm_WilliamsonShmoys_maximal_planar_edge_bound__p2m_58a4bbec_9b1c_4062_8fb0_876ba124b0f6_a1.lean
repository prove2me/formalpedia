-- Prove2me | Theorems.hex_8c.hex_52.Thm_WilliamsonShmoys_maximal_planar_edge_bound__p2m_58a4bbec_9b1c_4062_8fb0_876ba124b0f6_a1
-- name    : WilliamsonShmoys.maximal_planar_edge_bound__p2m_58a4bbec_9b1c_4062_8fb0_876ba124b0f6_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T12:00:08.794195+00:00
-- url     : https://prove2.me/theorems/8c529230-1112-4d69-b114-c8b4c325bece
-- title:
--   Edge count of a maximal planar graph
-- statement:
--   A finite simple graph on at least three vertices that is maximal among planar graphs on that vertex set has exactly 3|V| − 6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_edge_bound__p2m_58a4bbec_9b1c_4062_8fb0_876ba124b0f6_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : HasPlanarDrawingOn H)
    (hmax : ∀ K : SimpleGraph V,
      (∀ u v : V, H.Adj u v → K.Adj u v) →
      HasPlanarDrawingOn K → K = H)
    (hcard : 3 ≤ Fintype.card V) :
    H.edgeFinset.card + 6 = 3 * Fintype.card V := by sorry
