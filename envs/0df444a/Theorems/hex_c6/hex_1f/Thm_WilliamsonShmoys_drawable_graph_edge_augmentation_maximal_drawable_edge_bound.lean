-- Prove2me | Theorems.hex_c6.hex_1f.Thm_WilliamsonShmoys_drawable_graph_edge_augmentation_maximal_drawable_edge_bound
-- name    : WilliamsonShmoys.drawable_graph_edge_augmentation_maximal_drawable_edge_bound
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T23:58:03.683127+00:00
-- url     : https://prove2.me/theorems/c61f36e7-b801-48d3-9f7d-6b57b6cb5e6e
-- title:
--   Edge bound for a maximal drawable graph
-- statement:
--   A drawable graph on at least three vertices that admits no strictly larger drawable graph on the same vertex type has at least 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

set_option autoImplicit false

theorem WilliamsonShmoys.drawable_graph_edge_augmentation_maximal_drawable_edge_bound
    {V : Type} [Fintype V] [LinearOrder V]
    (Y : SimpleGraph V)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn Y)
    (hV : 3 ≤ Fintype.card V)
    (hmax : ∀ Z : SimpleGraph V, Y < Z → ¬ WilliamsonShmoys.HasPlanarDrawingOn Z) :
    3 * Fintype.card V ≤ Y.edgeSet.ncard + 6 := by sorry
