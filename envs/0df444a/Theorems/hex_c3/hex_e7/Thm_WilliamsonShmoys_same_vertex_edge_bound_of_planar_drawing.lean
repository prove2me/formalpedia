-- Prove2me | Theorems.hex_c3.hex_e7.Thm_WilliamsonShmoys_same_vertex_edge_bound_of_planar_drawing
-- name    : WilliamsonShmoys.same_vertex_edge_bound_of_planar_drawing
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T12:23:39.598251+00:00
-- url     : https://prove2.me/theorems/c3e7ef2c-f13a-4fc1-98cd-88c2a8ff08b1
-- title:
--   Edge bound for a planar drawing on a fixed vertex type
-- statement:
--   A simple graph with a crossing-free drawing on a finite vertex type of size at least three has at most 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.same_vertex_edge_bound_of_planar_drawing
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hV : 3 <= Fintype.card V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G) :
    G.edgeSet.ncard <= 3 * Fintype.card V - 6 := by sorry
