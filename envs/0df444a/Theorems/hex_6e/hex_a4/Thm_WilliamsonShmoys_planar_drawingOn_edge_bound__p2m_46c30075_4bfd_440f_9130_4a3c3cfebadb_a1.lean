-- Prove2me | Theorems.hex_6e.hex_a4.Thm_WilliamsonShmoys_planar_drawingOn_edge_bound__p2m_46c30075_4bfd_440f_9130_4a3c3cfebadb_a1
-- name    : WilliamsonShmoys.planar_drawingOn_edge_bound__p2m_46c30075_4bfd_440f_9130_4a3c3cfebadb_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T18:59:16.239985+00:00
-- url     : https://prove2.me/theorems/6ea4c7f0-554c-4055-b163-042ee1bb88bc
-- title:
--   Edge bound for a finite planar drawing
-- statement:
--   Any finite simple graph with at least three vertices that admits the specified crossing-free drawing has at most 3|V|−6 edges, regardless of whether it is maximal.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_drawingOn_edge_bound__p2m_46c30075_4bfd_440f_9130_4a3c3cfebadb_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hCard : 3 ≤ Fintype.card V) :
    G.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by sorry
