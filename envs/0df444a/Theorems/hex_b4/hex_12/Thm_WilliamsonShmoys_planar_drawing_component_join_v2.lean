-- Prove2me | Theorems.hex_b4.hex_12.Thm_WilliamsonShmoys_planar_drawing_component_join_v2
-- name    : WilliamsonShmoys.planar_drawing_component_join_v2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T00:56:23.272022+00:00
-- url     : https://prove2.me/theorems/b4123b30-f358-4655-b0c8-c3d4b373faf1
-- title:
--   Join components of a planar drawing
-- statement:
--   A finite graph with at least three vertices and a crossing-free drawing can be extended, on the same vertices, to a connected graph that still has a crossing-free drawing and contains all original edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_drawing_component_join_v2
    {V : Type} [Fintype V] [LinearOrder V]
    (L : SimpleGraph V) (hLdraw : HasPlanarDrawingOn L)
    (hCard : 3 ≤ Fintype.card V) :
    ∃ H : SimpleGraph V,
      L.edgeSet ⊆ H.edgeSet ∧
      H.Connected ∧
      HasPlanarDrawingOn H := by sorry
