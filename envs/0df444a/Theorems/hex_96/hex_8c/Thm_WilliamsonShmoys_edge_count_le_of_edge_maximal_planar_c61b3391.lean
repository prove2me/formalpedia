-- Prove2me | Theorems.hex_96.hex_8c.Thm_WilliamsonShmoys_edge_count_le_of_edge_maximal_planar_c61b3391
-- name    : WilliamsonShmoys.edge_count_le_of_edge_maximal_planar_c61b3391
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T05:40:24.377316+00:00
-- url     : https://prove2.me/theorems/968cbb16-b1e9-474d-9749-5064165cc919
-- title:
--   Euler edge bound for an edge-maximal drawn graph
-- statement:
--   A finite simple graph with at least three vertices that has a crossing-free drawing and is maximal among drawn supergraphs on the same vertices has at most `3|V| - 6` edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.edge_count_le_of_edge_maximal_planar_c61b3391
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hmax : ∀ K : SimpleGraph V,
      H ≤ K → WilliamsonShmoys.HasPlanarDrawingOn K → K = H) :
    H.edgeSet.ncard ≤ 3 * Fintype.card V - 6 := by sorry
