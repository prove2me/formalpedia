-- Prove2me | Theorems.hex_86.hex_cd.Thm_WilliamsonShmoys_planarDrawingOn_subgraph__p2m_03e90475_cbaa_4d30_84cc_f87b4a621968_a1
-- name    : WilliamsonShmoys.planarDrawingOn_subgraph__p2m_03e90475_cbaa_4d30_84cc_f87b4a621968_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T00:54:08.251795+00:00
-- url     : https://prove2.me/theorems/86cd48f0-44c2-4298-9327-0851762fe5c4
-- title:
--   Planar drawing is inherited by subgraphs
-- statement:
--   If a graph on a finite linearly ordered vertex type has a crossing-free drawing, every subgraph on the same vertices has one by reusing the same drawing witnesses.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
open WilliamsonShmoys

theorem WilliamsonShmoys.planarDrawingOn_subgraph__p2m_03e90475_cbaa_4d30_84cc_f87b4a621968_a1
    {V : Type} [Fintype V] [LinearOrder V]
    {G H : SimpleGraph V} (hGH : G ≤ H) (hH : HasPlanarDrawingOn H) :
    HasPlanarDrawingOn G := by sorry
