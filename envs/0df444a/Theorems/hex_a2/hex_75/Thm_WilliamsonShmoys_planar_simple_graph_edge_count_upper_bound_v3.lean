-- Prove2me | Theorems.hex_a2.hex_75.Thm_WilliamsonShmoys_planar_simple_graph_edge_count_upper_bound_v3
-- name    : WilliamsonShmoys.planar_simple_graph_edge_count_upper_bound_v3
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T06:08:12.21867+00:00
-- url     : https://prove2.me/theorems/a275953f-8258-4738-a07a-5da7fa662a68
-- title:
--   Planar simple graph edge count upper bound
-- statement:
--   A finite simple graph with at least three vertices that has a crossing-free drawing has at most 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib.Data.Set.Card

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_simple_graph_edge_count_upper_bound_v3
    {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hNdraw : WilliamsonShmoys.HasPlanarDrawingOn N) :
    N.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by sorry
