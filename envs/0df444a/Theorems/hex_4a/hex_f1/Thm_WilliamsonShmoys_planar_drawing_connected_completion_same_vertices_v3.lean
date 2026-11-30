-- Prove2me | Theorems.hex_4a.hex_f1.Thm_WilliamsonShmoys_planar_drawing_connected_completion_same_vertices_v3
-- name    : WilliamsonShmoys.planar_drawing_connected_completion_same_vertices_v3
-- status  : Disproved
-- author  : @Eyal1990
-- created : 2026-10-27T03:48:03.34998+00:00
-- url     : https://prove2.me/theorems/4af1ea9c-7c95-4c94-bc51-a9349c6adb28
-- title:
--   Connected completion of a drawable graph on the same vertices
-- statement:
--   Any finite drawable simple graph can be extended on the same vertex type to a connected graph that still has a planar drawing.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_drawing_connected_completion_same_vertices_v3
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn H) :
    ∃ J : SimpleGraph V, H ≤ J ∧
      WilliamsonShmoys.HasPlanarDrawingOn J ∧ J.Connected := by sorry
