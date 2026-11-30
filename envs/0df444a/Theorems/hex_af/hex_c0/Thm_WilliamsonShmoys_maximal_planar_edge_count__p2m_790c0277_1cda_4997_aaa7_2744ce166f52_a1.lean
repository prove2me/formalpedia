-- Prove2me | Theorems.hex_af.hex_c0.Thm_WilliamsonShmoys_maximal_planar_edge_count__p2m_790c0277_1cda_4997_aaa7_2744ce166f52_a1
-- name    : WilliamsonShmoys.maximal_planar_edge_count__p2m_790c0277_1cda_4997_aaa7_2744ce166f52_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T15:33:56.328036+00:00
-- url     : https://prove2.me/theorems/afc05135-ebe6-4750-8043-cdffdef73084
-- title:
--   Edge count of a maximal planar graph
-- statement:
--   A maximal graph with a crossing-free drawing and at least three vertices has exactly 3|V| − 6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

theorem WilliamsonShmoys.maximal_planar_edge_count__p2m_790c0277_1cda_4997_aaa7_2744ce166f52_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hcard : 3 ≤ Fintype.card V)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hmax : ∀ L : SimpleGraph V,
      WilliamsonShmoys.HasPlanarDrawingOn L → H ≤ L → L = H) :
    (letI : DecidableRel H.Adj := Classical.decRel H.Adj
     H.edgeFinset.card + 6 = 3 * Fintype.card V) := by sorry
