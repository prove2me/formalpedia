-- Prove2me | Theorems.hex_8e.hex_f0.Thm_WilliamsonShmoys_planar_drawing_cross_component_edge_extension
-- name    : WilliamsonShmoys.planar_drawing_cross_component_edge_extension
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T00:08:32.654921+00:00
-- url     : https://prove2.me/theorems/8ef063d8-fc31-45fd-a274-8f1380d3dd88
-- title:
--   Add a planar edge between unreachable vertices
-- statement:
--   If two vertices of a graph with a crossing-free drawing are not connected by a path, the graph can be extended by an edge between them while retaining a crossing-free drawing and all original edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_cross_component_edge_extension
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (u v : V)
    (hUnreachable : ¬ H.Reachable u v) :
    ∃ K : SimpleGraph V,
      H ≤ K ∧ WilliamsonShmoys.HasPlanarDrawingOn K ∧ K.Adj u v := by
  sorry
