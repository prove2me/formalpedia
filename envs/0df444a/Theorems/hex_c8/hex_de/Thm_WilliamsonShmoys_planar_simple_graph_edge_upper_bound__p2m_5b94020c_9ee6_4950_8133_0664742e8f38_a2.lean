-- Prove2me | Theorems.hex_c8.hex_de.Thm_WilliamsonShmoys_planar_simple_graph_edge_upper_bound__p2m_5b94020c_9ee6_4950_8133_0664742e8f38_a2
-- name    : WilliamsonShmoys.planar_simple_graph_edge_upper_bound__p2m_5b94020c_9ee6_4950_8133_0664742e8f38_a2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T10:47:46.282064+00:00
-- url     : https://prove2.me/theorems/c8dec60d-3fdd-4fb5-8444-9b5582b11fa1
-- title:
--   Planar simple graph edge upper bound
-- statement:
--   A finite drawable simple graph on at least three vertices has at most three times its number of vertices minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_simple_graph_edge_upper_bound__p2m_5b94020c_9ee6_4950_8133_0664742e8f38_a2
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G) :
    G.edgeSet.ncard ≤ 3 * Fintype.card V - 6 := by sorry
