-- Prove2me | Theorems.hex_bf.hex_b4.Thm_WilliamsonShmoys_planar_edge_bound_connected_induced__p2m_66ade5d4_3842_4532_bbd5_36e43a15d1f5_a1
-- name    : WilliamsonShmoys.planar_edge_bound_connected_induced__p2m_66ade5d4_3842_4532_bbd5_36e43a15d1f5_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T05:24:33.957361+00:00
-- url     : https://prove2.me/theorems/bfb48bad-a912-467d-9a83-873a376cfdde
-- title:
--   Euler bound for connected induced planar subgraphs
-- statement:
--   Every connected induced subgraph on at least three vertices inherits a crossing-free drawing and satisfies the Euler planar edge bound.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

theorem WilliamsonShmoys.planar_edge_bound_connected_induced__p2m_66ade5d4_3842_4532_bbd5_36e43a15d1f5_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (s : Finset V)
    (hconn : (H.induce (↑s : Set V)).Connected)
    (hCard : 3 ≤ Fintype.card {v // v ∈ s}) :
    (H.induce (↑s : Set V)).edgeSet.ncard + 6 ≤
      3 * Fintype.card {v // v ∈ s} := by sorry
