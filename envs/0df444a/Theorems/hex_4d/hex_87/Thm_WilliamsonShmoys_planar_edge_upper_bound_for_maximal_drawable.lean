-- Prove2me | Theorems.hex_4d.hex_87.Thm_WilliamsonShmoys_planar_edge_upper_bound_for_maximal_drawable
-- name    : WilliamsonShmoys.planar_edge_upper_bound_for_maximal_drawable
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T11:35:20.734997+00:00
-- url     : https://prove2.me/theorems/4d87f36a-d084-4bd0-aa3c-37e32c8541d5
-- title:
--   Edge bound for a drawable simple graph
-- statement:
--   Every drawable simple graph on at least three finite vertices has at most 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_edge_upper_bound_for_maximal_drawable
    {V : Type} [Fintype V] [LinearOrder V]
    (T : SimpleGraph V)
    (hT : WilliamsonShmoys.HasPlanarDrawingOn T)
    (hV : 3 ≤ Fintype.card V) :
    T.edgeSet.ncard ≤ 3 * Fintype.card V - 6 := by sorry
