-- Prove2me | Theorems.hex_a8.hex_92.Thm_WilliamsonShmoys_maximal_planar_edge_bound_88c6cb28_d980_4ba8_aca2_3c8dda9dfd09
-- name    : WilliamsonShmoys.maximal_planar_edge_bound_88c6cb28_d980_4ba8_aca2_3c8dda9dfd09
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T06:53:10.221884+00:00
-- url     : https://prove2.me/theorems/a892e21d-f0b1-46d8-aa3e-6bef035bbbcd
-- title:
--   Edge bound for a maximal planar graph
-- statement:
--   A maximal finite simple graph with a crossing-free drawing and at least three vertices has at most three times its vertex count minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_edge_bound_88c6cb28_d980_4ba8_aca2_3c8dda9dfd09
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hMaximal : ∀ K : SimpleGraph V,
      H ≤ K → WilliamsonShmoys.HasPlanarDrawingOn K → K ≤ H) :
    H.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by sorry
