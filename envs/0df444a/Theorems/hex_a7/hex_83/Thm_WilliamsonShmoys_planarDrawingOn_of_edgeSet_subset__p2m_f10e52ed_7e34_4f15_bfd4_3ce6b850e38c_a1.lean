-- Prove2me | Theorems.hex_a7.hex_83.Thm_WilliamsonShmoys_planarDrawingOn_of_edgeSet_subset__p2m_f10e52ed_7e34_4f15_bfd4_3ce6b850e38c_a1
-- name    : WilliamsonShmoys.planarDrawingOn_of_edgeSet_subset__p2m_f10e52ed_7e34_4f15_bfd4_3ce6b850e38c_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T13:01:44.621456+00:00
-- url     : https://prove2.me/theorems/a7838a02-8054-4971-b8a2-53d2586bf9c8
-- title:
--   Restrict a planar drawing to a spanning subgraph
-- statement:
--   A crossing-free drawing of a graph restricts to any spanning subgraph on the same vertex type. Keep the vertex placement and every edge arc from the original drawing; the subgraph's edge conditions are a subset of the original conditions.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

theorem WilliamsonShmoys.planarDrawingOn_of_edgeSet_subset__p2m_f10e52ed_7e34_4f15_bfd4_3ce6b850e38c_a1
    {V : Type} [Fintype V] [LinearOrder V]
    {L T : SimpleGraph V}
    (hT : WilliamsonShmoys.HasPlanarDrawingOn T)
    (hLT : L.edgeSet ⊆ T.edgeSet) :
    WilliamsonShmoys.HasPlanarDrawingOn L := by sorry
