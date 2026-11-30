-- Prove2me | Theorems.hex_8e.hex_79.Thm_WilliamsonShmoys_planar_drawing_edge_count_upper__p2m_edc88f1d_7cba_486d_81b0_878aedf6c669_a2
-- name    : WilliamsonShmoys.planar_drawing_edge_count_upper__p2m_edc88f1d_7cba_486d_81b0_878aedf6c669_a2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T09:48:37.599013+00:00
-- url     : https://prove2.me/theorems/8e79e998-aff8-4ed4-8767-b60047b8c9f0
-- title:
--   Euler upper bound for a finite planar drawing
-- statement:
--   Every finite simple graph with a crossing-free drawing and at least three vertices has at most `3 |V| − 6` edges. This isolates the Euler counting step and does not require maximality.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_drawing_edge_count_upper__p2m_edc88f1d_7cba_486d_81b0_878aedf6c669_a2
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) (hH : HasPlanarDrawingOn H)
    (hCard : 3 ≤ Fintype.card V) :
    H.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by sorry
