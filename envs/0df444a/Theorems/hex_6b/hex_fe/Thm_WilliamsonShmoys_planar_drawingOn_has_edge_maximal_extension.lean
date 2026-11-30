-- Prove2me | Theorems.hex_6b.hex_fe.Thm_WilliamsonShmoys_planar_drawingOn_has_edge_maximal_extension
-- name    : WilliamsonShmoys.planar_drawingOn_has_edge_maximal_extension
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T10:43:04.342736+00:00
-- url     : https://prove2.me/theorems/6bfe414a-9d64-4d8a-9732-842243ac55fc
-- title:
--   A planar drawing has an edge-maximal extension
-- statement:
--   Every graph with a drawing satisfying HasPlanarDrawingOn is contained in an edge-maximal graph on the same vertex type that also has such a drawing.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawingOn_has_edge_maximal_extension
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) (hH : WilliamsonShmoys.HasPlanarDrawingOn H) :
    ∃ K : SimpleGraph V,
      H ≤ K ∧ WilliamsonShmoys.HasPlanarDrawingOn K ∧
      ∀ L : SimpleGraph V,
        K ≤ L → WilliamsonShmoys.HasPlanarDrawingOn L → L ≤ K := by
  sorry
