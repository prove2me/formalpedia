-- Prove2me | Theorems.hex_a0.hex_97.Thm_WilliamsonShmoys_exists_edgeMaximal_planar_supergraph_same_vertex__p2m_3ee6bacb_2bd6_4aaa_b06f_7ea404afd915_a1
-- name    : WilliamsonShmoys.exists_edgeMaximal_planar_supergraph_same_vertex__p2m_3ee6bacb_2bd6_4aaa_b06f_7ea404afd915_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T04:55:17.734249+00:00
-- url     : https://prove2.me/theorems/a0973674-29d4-4161-bc87-675ff12ad37c
-- title:
--   Existence of an edge-maximal drawable supergraph on the same vertices
-- statement:
--   Every drawable finite simple graph has a drawable supergraph on the same vertex set that is maximal among drawable supergraphs.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.exists_edgeMaximal_planar_supergraph_same_vertex__p2m_3ee6bacb_2bd6_4aaa_b06f_7ea404afd915_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hG : HasPlanarDrawingOn G) :
    ∃ H : SimpleGraph V, G ≤ H ∧ HasPlanarDrawingOn H ∧
      ∀ K : SimpleGraph V, H ≤ K → HasPlanarDrawingOn K → K = H := by
  sorry
