-- Prove2me | Theorems.hex_d9.hex_34.Thm_WilliamsonShmoys_exists_edge_maximal_planar_supergraph__p2m_63ca304f_09ca_4fb0_945d_2eb65f783053_a2
-- name    : WilliamsonShmoys.exists_edge_maximal_planar_supergraph__p2m_63ca304f_09ca_4fb0_945d_2eb65f783053_a2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T01:24:19.768981+00:00
-- url     : https://prove2.me/theorems/d934a96d-3b94-4b2e-8111-69458fa85747
-- title:
--   Existence of an edge-maximal planar supergraph
-- statement:
--   Every drawable finite simple graph has a drawable supergraph on the same vertices that is maximal under adding edges while retaining a planar drawing. This isolates the finite selection step from the topological edge bound.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

theorem WilliamsonShmoys.exists_edge_maximal_planar_supergraph__p2m_63ca304f_09ca_4fb0_945d_2eb65f783053_a2
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hDraw : WilliamsonShmoys.HasPlanarDrawingOn H) :
    ∃ K : SimpleGraph V,
      H.edgeSet ⊆ K.edgeSet ∧
      WilliamsonShmoys.HasPlanarDrawingOn K ∧
      ∀ L : SimpleGraph V,
        K.edgeSet ⊆ L.edgeSet →
        WilliamsonShmoys.HasPlanarDrawingOn L →
        L.edgeSet ⊆ K.edgeSet := by sorry
