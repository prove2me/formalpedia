-- Prove2me | Theorems.hex_c9.hex_50.Thm_WilliamsonShmoys_maximal_planar_edge_count_44d3f95a_e4af_4a94_b096_ba30239a3f07
-- name    : WilliamsonShmoys.maximal_planar_edge_count_44d3f95a_e4af_4a94_b096_ba30239a3f07
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T16:03:21.992988+00:00
-- url     : https://prove2.me/theorems/c9504d43-439f-48f5-9c1d-7c90f019cbdd
-- title:
--   Euler edge count for an edge-maximal drawable graph
-- statement:
--   An edge-maximal drawable simple graph with at least three vertices has exactly three times its vertex count minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_edge_count_44d3f95a_e4af_4a94_b096_ba30239a3f07
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hMax : ∀ K : SimpleGraph V,
      H ≤ K → WilliamsonShmoys.HasPlanarDrawingOn K → K ≤ H) :
    H.edgeSet.ncard + 6 = 3 * Fintype.card V := by
  sorry
