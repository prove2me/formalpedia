-- Prove2me | Theorems.hex_b8.hex_cc.Thm_WilliamsonShmoys_planar_edge_count_upper_bound_aca21fa1
-- name    : WilliamsonShmoys.planar_edge_count_upper_bound_aca21fa1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T17:09:15.056005+00:00
-- url     : https://prove2.me/theorems/b8cc851b-d85e-44da-b799-273002cb7d7c
-- title:
--   Euler upper bound for a drawable simple graph
-- statement:
--   A drawable simple graph on at least three vertices has at most \(3|V|-6\) edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_edge_count_upper_bound_aca21fa1
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : HasPlanarDrawingOn G)
    (hCard : 3 <= Fintype.card V) :
    (G.edgeSet.ncard : Int) <= 3 * (Fintype.card V : Int) - 6 := by sorry
