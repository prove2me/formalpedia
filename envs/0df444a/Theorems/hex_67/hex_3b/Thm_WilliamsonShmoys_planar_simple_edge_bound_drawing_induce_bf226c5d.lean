-- Prove2me | Theorems.hex_67.hex_3b.Thm_WilliamsonShmoys_planar_simple_edge_bound_drawing_induce_bf226c5d
-- name    : WilliamsonShmoys.planar_simple_edge_bound_drawing_induce_bf226c5d
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T06:37:40.742208+00:00
-- url     : https://prove2.me/theorems/673b9b89-f59a-4912-9124-0b38b2117975
-- title:
--   Induced subgraphs inherit this planar drawing
-- statement:
--   Restricting the vertices and edges of a crossing-free drawing to an induced subgraph preserves the drawing conditions. An explicit finite instance on the subtype is required for the drawing predicate.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

theorem WilliamsonShmoys.planar_simple_edge_bound_drawing_induce_bf226c5d
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (S : Set V) [Fintype S] :
    WilliamsonShmoys.HasPlanarDrawingOn (G.induce S) := by sorry
