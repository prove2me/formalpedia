-- Prove2me | Theorems.hex_a5.hex_44.Thm_WilliamsonShmoys_planar_graph_has_triangulating_extension__p2m_1863c0cc_84bc_4e3a_b61f_07ce03271d4c_a1
-- name    : WilliamsonShmoys.planar_graph_has_triangulating_extension__p2m_1863c0cc_84bc_4e3a_b61f_07ce03271d4c_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T04:28:02.54998+00:00
-- url     : https://prove2.me/theorems/a5443f4e-9d41-4300-b6d5-4cb884e21163
-- title:
--   Every finite planar drawing has a triangulated supergraph
-- statement:
--   Any drawable finite simple graph on at least three vertices has a drawable supergraph on the same vertices whose edge count is 3 times the vertex count minus 6. A proof can straighten the finite drawing into a plane embedding, augment it to a triangulation, and use Euler's formula.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

theorem WilliamsonShmoys.planar_graph_has_triangulating_extension__p2m_1863c0cc_84bc_4e3a_b61f_07ce03271d4c_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (J : SimpleGraph V)
    (hDraw : WilliamsonShmoys.HasPlanarDrawingOn J)
    (hV : 3 ≤ Fintype.card V) :
    ∃ K : SimpleGraph V,
      J ≤ K ∧
      WilliamsonShmoys.HasPlanarDrawingOn K ∧
      K.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
