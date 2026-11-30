-- Prove2me | Theorems.hex_7d.hex_a2.Thm_WilliamsonShmoys_exists_edge_maximal_planar_supergraph_on_vertices
-- name    : WilliamsonShmoys.exists_edge_maximal_planar_supergraph_on_vertices
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T09:52:16.961884+00:00
-- url     : https://prove2.me/theorems/7da20cd7-31be-45fa-aa4a-f77ad792981c
-- title:
--   Extend a drawable graph to an edge-maximal drawable supergraph
-- statement:
--   On a finite vertex type, every drawable graph has a drawable supergraph that is maximal among drawable supergraphs on the same vertices. Choose, from the finite set of possible edge sets, one with the greatest number of edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

set_option autoImplicit false

theorem WilliamsonShmoys.exists_edge_maximal_planar_supergraph_on_vertices {V : Type} [Fintype V] [LinearOrder V] (K : SimpleGraph V) (hK : WilliamsonShmoys.HasPlanarDrawingOn K) : ∃ L : SimpleGraph V, K ≤ L ∧ WilliamsonShmoys.HasPlanarDrawingOn L ∧ ∀ M : SimpleGraph V, L ≤ M → WilliamsonShmoys.HasPlanarDrawingOn M → M = L := by sorry
