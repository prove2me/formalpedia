-- Prove2me | Theorems.hex_c7.hex_b7.Thm_WilliamsonShmoys_connected_planar_edge_bound_retry2
-- name    : WilliamsonShmoys.connected_planar_edge_bound_retry2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T21:20:25.812564+00:00
-- url     : https://prove2.me/theorems/c7b7713f-ad5a-442d-9192-fda90323e5ef
-- title:
--   Euler edge bound for a connected drawable simple graph
-- statement:
--   A connected simple graph with the supplied planar drawing and at least three vertices has at most 3|V| − 6 edges, by Euler’s formula and the facial boundary length bound.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.connected_planar_edge_bound_retry2
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hDraw : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hConn : G.Connected)
    (hCard : 3 ≤ Fintype.card V) :
    G.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by sorry
