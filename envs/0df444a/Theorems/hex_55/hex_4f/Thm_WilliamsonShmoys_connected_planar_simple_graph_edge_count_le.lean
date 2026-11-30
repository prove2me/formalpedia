-- Prove2me | Theorems.hex_55.hex_4f.Thm_WilliamsonShmoys_connected_planar_simple_graph_edge_count_le
-- name    : WilliamsonShmoys.connected_planar_simple_graph_edge_count_le
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T04:15:32.055919+00:00
-- url     : https://prove2.me/theorems/554fbd8e-6ca0-4d8b-a9fd-83e5b1550f25
-- title:
--   Connected planar simple graph edge-count bound
-- statement:
--   A connected simple graph on at least three finite vertices with a crossing-free planar drawing has at most three times its vertex count minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.connected_planar_simple_graph_edge_count_le
    {V : Type} [Fintype V] [LinearOrder V]
    (P : SimpleGraph V)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn P)
    (hconn : P.Connected)
    (hV : 3 <= Fintype.card V) :
    P.edgeSet.ncard <= 3 * Fintype.card V - 6 := by sorry
