-- Prove2me | Theorems.hex_9b.hex_08.Thm_WilliamsonShmoys_planar_edge_bound__p2m_c50fd7db_db60_4155_a74b_9f8219c920fe_a1
-- name    : WilliamsonShmoys.planar_edge_bound__p2m_c50fd7db_db60_4155_a74b_9f8219c920fe_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T09:56:47.836978+00:00
-- url     : https://prove2.me/theorems/9b08eb37-0425-4716-9cc5-15361e8590de
-- title:
--   Edge bound for a simple planar graph
-- statement:
--   A finite simple graph on at least three vertices with the supplied crossing-free drawing has at most 3|V|−6 edges. This is the quantitative planar bound needed to prove the target’s face-incidence inequality. An independent proof route is to use facial boundary walks: their total length is twice the number of edges, each has length at least three under the simple-graph and size hypotheses, and Euler’s formula then yields the stated bound. Its remaining core is the same plane-embedding and facial-walk justification as the first child.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
open WilliamsonShmoys

theorem WilliamsonShmoys.planar_edge_bound__p2m_c50fd7db_db60_4155_a74b_9f8219c920fe_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hPlanar : HasPlanarDrawingOn H)
    (hV : 3 <= Fintype.card V) :
    H.edgeSet.ncard + 6 <= 3 * Fintype.card V := by sorry
