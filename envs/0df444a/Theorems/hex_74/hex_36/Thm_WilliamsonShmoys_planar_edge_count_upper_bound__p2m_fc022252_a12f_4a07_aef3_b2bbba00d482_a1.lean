-- Prove2me | Theorems.hex_74.hex_36.Thm_WilliamsonShmoys_planar_edge_count_upper_bound__p2m_fc022252_a12f_4a07_aef3_b2bbba00d482_a1
-- name    : WilliamsonShmoys.planar_edge_count_upper_bound__p2m_fc022252_a12f_4a07_aef3_b2bbba00d482_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T05:14:50.36899+00:00
-- url     : https://prove2.me/theorems/74363dfc-5510-4e30-bbc0-84ec4a079719
-- title:
--   Planar simple graph edge upper bound
-- statement:
--   Every simple graph with a crossing-free drawing and at least three vertices has at most 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_edge_count_upper_bound__p2m_fc022252_a12f_4a07_aef3_b2bbba00d482_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hK : HasPlanarDrawingOn K)
    (hcard : 3 <= Fintype.card V) :
    (letI : DecidableRel K.Adj := Classical.decRel K.Adj;
     K.edgeFinset.card <= 3 * Fintype.card V - 6) := by
  sorry
