-- Prove2me | Theorems.hex_d6.hex_2f.Thm_WilliamsonShmoys_planar_graph_edge_count_upper_bound__p2m_7ed45ce9_fab7_4799_9a3a_4afc5611b50c_a2
-- name    : WilliamsonShmoys.planar_graph_edge_count_upper_bound__p2m_7ed45ce9_fab7_4799_9a3a_4afc5611b50c_a2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T04:41:28.96849+00:00
-- url     : https://prove2.me/theorems/d62f521f-25cd-4ab7-9962-c745608392d5
-- title:
--   Planar graph edge upper bound
-- statement:
--   A finite simple graph with a crossing-free drawing and at least three vertices has at most three times its number of vertices minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_graph_edge_count_upper_bound__p2m_7ed45ce9_fab7_4799_9a3a_4afc5611b50c_a2
    {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V) (hDraw : HasPlanarDrawingOn N)
    (hV : 3 ≤ Fintype.card V) :
    N.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by
  sorry
