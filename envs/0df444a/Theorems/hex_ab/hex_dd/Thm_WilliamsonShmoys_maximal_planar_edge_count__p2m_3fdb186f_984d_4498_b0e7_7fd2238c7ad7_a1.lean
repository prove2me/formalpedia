-- Prove2me | Theorems.hex_ab.hex_dd.Thm_WilliamsonShmoys_maximal_planar_edge_count__p2m_3fdb186f_984d_4498_b0e7_7fd2238c7ad7_a1
-- name    : WilliamsonShmoys.maximal_planar_edge_count__p2m_3fdb186f_984d_4498_b0e7_7fd2238c7ad7_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T20:13:47.139597+00:00
-- url     : https://prove2.me/theorems/abdda8c5-f5c1-4e5d-b801-c7084d469782
-- title:
--   Edge count of a maximal drawable simple graph
-- statement:
--   A drawable simple graph on at least three vertices that is maximal among drawable supergraphs on the same vertex set has exactly 3n − 6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_edge_count__p2m_3fdb186f_984d_4498_b0e7_7fd2238c7ad7_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hmax : ∀ K : SimpleGraph V,
      H ≤ K → WilliamsonShmoys.HasPlanarDrawingOn K → K ≤ H)
    (hV : 3 ≤ Fintype.card V) :
    H.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
