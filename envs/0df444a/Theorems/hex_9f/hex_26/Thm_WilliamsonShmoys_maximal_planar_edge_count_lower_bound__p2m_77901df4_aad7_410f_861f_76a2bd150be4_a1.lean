-- Prove2me | Theorems.hex_9f.hex_26.Thm_WilliamsonShmoys_maximal_planar_edge_count_lower_bound__p2m_77901df4_aad7_410f_861f_76a2bd150be4_a1
-- name    : WilliamsonShmoys.maximal_planar_edge_count_lower_bound__p2m_77901df4_aad7_410f_861f_76a2bd150be4_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T16:42:57.8018+00:00
-- url     : https://prove2.me/theorems/9f263aab-78fd-4368-8cb7-ace177486954
-- title:
--   Edge lower bound from planar maximality
-- statement:
--   A drawable finite simple graph on at least three vertices that admits no drawable supergraph on the same vertices has at least three times the number of vertices minus six edges. The intended route uses maximality to force a connected triangulation and then counts face-edge incidences with Euler’s formula.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_edge_count_lower_bound__p2m_77901df4_aad7_410f_861f_76a2bd150be4_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hV : 3 <= Fintype.card V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hmax : ∀ L : SimpleGraph V, G <= L → WilliamsonShmoys.HasPlanarDrawingOn L → L <= G) :
    letI : DecidableRel G.Adj := Classical.decRel G.Adj
    3 * Fintype.card V <= G.edgeFinset.card + 6 := by
  sorry
