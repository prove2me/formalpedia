-- Prove2me | Theorems.hex_59.hex_5b.Thm_WilliamsonShmoys_planar_drawing_maximal_extension__p2m_f4d7c237_0776_4adb_8bad_5150d3e32462_a1
-- name    : WilliamsonShmoys.planar_drawing_maximal_extension__p2m_f4d7c237_0776_4adb_8bad_5150d3e32462_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-31T22:01:22.726795+00:00
-- url     : https://prove2.me/theorems/595bf0cd-a721-4e41-8ab5-56fad7e5dea3
-- title:
--   Maximal drawable supergraph extension
-- statement:
--   Every drawable finite simple graph has a drawable supergraph on the same vertex type that is maximal under edge-set inclusion among drawable supergraphs.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_maximal_extension__p2m_f4d7c237_0776_4adb_8bad_5150d3e32462_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G) :
    ∃ H : SimpleGraph V,
      G.edgeSet ⊆ H.edgeSet ∧
      WilliamsonShmoys.HasPlanarDrawingOn H ∧
      (∀ K : SimpleGraph V, H.edgeSet ⊆ K.edgeSet →
        WilliamsonShmoys.HasPlanarDrawingOn K → K.edgeSet = H.edgeSet) := by
  sorry
