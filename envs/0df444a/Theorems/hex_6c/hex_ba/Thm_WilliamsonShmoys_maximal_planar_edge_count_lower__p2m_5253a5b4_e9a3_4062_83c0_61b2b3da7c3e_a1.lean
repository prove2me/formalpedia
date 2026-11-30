-- Prove2me | Theorems.hex_6c.hex_ba.Thm_WilliamsonShmoys_maximal_planar_edge_count_lower__p2m_5253a5b4_e9a3_4062_83c0_61b2b3da7c3e_a1
-- name    : WilliamsonShmoys.maximal_planar_edge_count_lower__p2m_5253a5b4_e9a3_4062_83c0_61b2b3da7c3e_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T02:43:26.749731+00:00
-- url     : https://prove2.me/theorems/6cba1714-c930-4f88-92aa-317652cac9b2
-- title:
--   Maximality forces the planar edge lower bound
-- statement:
--   A maximal planar graph on at least three vertices has at least 3n−6 edges. A proof can show maximality forces a triangulated embedding, then count edge-face incidences and apply Euler’s formula; the n=3 boundary is the triangle.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_edge_count_lower__p2m_5253a5b4_e9a3_4062_83c0_61b2b3da7c3e_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hplanar : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hmax : ∀ J : SimpleGraph V, H.edgeSet ⊆ J.edgeSet →
      WilliamsonShmoys.HasPlanarDrawingOn J → J.edgeSet = H.edgeSet)
    (hcard : 3 ≤ Fintype.card V) :
    3 * Fintype.card V ≤ H.edgeSet.ncard + 6 := by
  sorry
