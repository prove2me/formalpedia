-- Prove2me | Theorems.hex_c7.hex_f9.Thm_WilliamsonShmoys_connected_planar_edge_bound_from_drawing
-- name    : WilliamsonShmoys.connected_planar_edge_bound_from_drawing
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T05:17:29.082933+00:00
-- url     : https://prove2.me/theorems/c7f9b274-5887-4eda-b0e3-1d95d6356f2b
-- title:
--   Euler edge bound for a connected graph with a planar drawing
-- statement:
--   A connected finite simple graph with at least three vertices and a crossing-free drawing has at most three times its vertex count minus six edges. This is the connected Euler bound and is the main remaining obligation.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.connected_planar_edge_bound_from_drawing
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hconn : G.Connected)
    (hcard : 3 ≤ Fintype.card V) :
    G.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by sorry
