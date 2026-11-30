-- Prove2me | Theorems.hex_b0.hex_40.Thm_WilliamsonShmoys_planar_supergraph_triangulation_maximal_extension_a305a22a
-- name    : WilliamsonShmoys.planar_supergraph_triangulation_maximal_extension_a305a22a
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T08:31:10.47703+00:00
-- url     : https://prove2.me/theorems/b0404463-de9d-4159-8bed-065b7b0db0e5
-- title:
--   A drawable graph has a maximal drawable supergraph
-- statement:
--   On a finite vertex type, every drawable graph has a drawable supergraph that is maximal under graph inclusion. Prove this by considering the finite family of simple graphs on the given vertex type that contain H and have a planar drawing, then choosing one with maximum edge count.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_supergraph_triangulation_maximal_extension_a305a22a
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H) :
    ∃ K : SimpleGraph V,
      H ≤ K ∧ WilliamsonShmoys.HasPlanarDrawingOn K ∧
        ∀ L : SimpleGraph V,
          K ≤ L → WilliamsonShmoys.HasPlanarDrawingOn L → L ≤ K := by
  sorry
