-- Prove2me | Theorems.hex_78.hex_ba.Thm_WilliamsonShmoys_planar_drawing_has_maximal_planar_supergraph__p2m_80e34e39_9312_4353_9ec3_c3ff17c125fa_a1
-- name    : WilliamsonShmoys.planar_drawing_has_maximal_planar_supergraph__p2m_80e34e39_9312_4353_9ec3_c3ff17c125fa_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T00:37:02.316293+00:00
-- url     : https://prove2.me/theorems/78ba916f-f700-41ef-a045-eff3bbec17a0
-- title:
--   A planar drawing has a maximal same-vertex-set planar supergraph
-- statement:
--   Any graph with the supplied crossing-free drawing has a supergraph on the same vertices that admits such a drawing and is maximal under edge inclusion among graphs admitting such a drawing.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

theorem WilliamsonShmoys.planar_drawing_has_maximal_planar_supergraph__p2m_80e34e39_9312_4353_9ec3_c3ff17c125fa_a1 {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) (hDraw : WilliamsonShmoys.HasPlanarDrawingOn G) : ∃ H : SimpleGraph V, G.edgeSet ⊆ H.edgeSet ∧ WilliamsonShmoys.HasPlanarDrawingOn H ∧ (∀ K : SimpleGraph V, H.edgeSet ⊆ K.edgeSet → WilliamsonShmoys.HasPlanarDrawingOn K → K.edgeSet = H.edgeSet) := by sorry
