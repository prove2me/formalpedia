-- Prove2me | Theorems.hex_84.hex_97.Thm_WilliamsonShmoys_maximal_planar_drawing_edge_count_equality
-- name    : WilliamsonShmoys.maximal_planar_drawing_edge_count_equality
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T05:29:29.3201+00:00
-- url     : https://prove2.me/theorems/8497785c-5ec4-4c03-b10b-d0434c8bb6c8
-- title:
--   Edge count of a maximal planar drawing
-- statement:
--   A finite simple graph with a crossing-free drawing that is maximal under planar edge extension on its vertex type has exactly 3|V|−6 edges when it has at least three vertices.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_drawing_edge_count_equality
    {V : Type} [Fintype V] [LinearOrder V]
    (W : SimpleGraph V)
    (hW : WilliamsonShmoys.HasPlanarDrawingOn W)
    (hV : 3 <= Fintype.card V)
    (hmax : ∀ X : SimpleGraph V,
      LE.le W X → WilliamsonShmoys.HasPlanarDrawingOn X → LE.le X W) :
    W.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
