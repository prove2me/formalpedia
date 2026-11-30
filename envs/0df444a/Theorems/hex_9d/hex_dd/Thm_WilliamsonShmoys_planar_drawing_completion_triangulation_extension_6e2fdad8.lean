-- Prove2me | Theorems.hex_9d.hex_dd.Thm_WilliamsonShmoys_planar_drawing_completion_triangulation_extension_6e2fdad8
-- name    : WilliamsonShmoys.planar_drawing_completion_triangulation_extension_6e2fdad8
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T05:36:31.798481+00:00
-- url     : https://prove2.me/theorems/9ddd260a-fbe4-4ded-ae27-61e055e9256a
-- title:
--   Triangulation extension for a finite planar drawing
-- statement:
--   Every crossing-free drawing on a fixed finite vertex set with at least three vertices extends to a drawable supergraph on the same vertices with exactly 3|V| − 6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_drawing_completion_triangulation_extension_6e2fdad8 {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) (hDrawing : WilliamsonShmoys.HasPlanarDrawingOn G) (hV : 3 ≤ Fintype.card V) : ∃ H : SimpleGraph V, G ≤ H ∧ WilliamsonShmoys.HasPlanarDrawingOn H ∧ 3 * Fintype.card V = H.edgeSet.ncard + 6 := by sorry
