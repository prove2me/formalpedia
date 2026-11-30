-- Prove2me | Theorems.hex_4f.hex_83.Thm_WilliamsonShmoys_maximal_planar_edge_count_for_face_equations_e944d3e8
-- name    : WilliamsonShmoys.maximal_planar_edge_count_for_face_equations_e944d3e8
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T01:46:57.556277+00:00
-- url     : https://prove2.me/theorems/4f830026-f596-45f2-a5ad-8bfda28870a2
-- title:
--   Edge count of a maximal planar graph for face equations
-- statement:
--   A drawable finite simple graph on at least three vertices that is maximal among drawable supergraphs on the same vertex type has three times as many vertices minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_edge_count_for_face_equations_e944d3e8
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V)
    (hDraw : WilliamsonShmoys.HasPlanarDrawingOn M)
    (hMax : ∀ N : SimpleGraph V,
      M.edgeSet ⊆ N.edgeSet →
      WilliamsonShmoys.HasPlanarDrawingOn N →
      N.edgeSet ⊆ M.edgeSet)
    (hV : 3 ≤ Fintype.card V) :
    M.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
