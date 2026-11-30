-- Prove2me | Theorems.hex_c2.hex_46.Thm_WilliamsonShmoys_planar_edge_upper_bound_3daebd93
-- name    : WilliamsonShmoys.planar_edge_upper_bound_3daebd93
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T21:49:53.137281+00:00
-- url     : https://prove2.me/theorems/c246da51-1a55-45d2-95fc-5d4fdd980172
-- title:
--   Planar simple graphs have at most 3n−6 edges
-- statement:
--   Any simple graph with a drawing satisfying HasPlanarDrawingOn and at least three vertices has at most 3n−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.planar_edge_upper_bound_3daebd93 {V : Type} [Fintype V] [LinearOrder V] (K : SimpleGraph V) (hV : 3 <= Fintype.card V) (hK : WilliamsonShmoys.HasPlanarDrawingOn K) : K.edgeSet.ncard <= 3 * Fintype.card V - 6 := by sorry
