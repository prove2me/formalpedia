-- Prove2me | Theorems.hex_4e.hex_fb.Thm_WilliamsonShmoys_planar_supergraph_edge_count_lower__p2m_ce0752f6_2cc0_436b_9908_f6f14786777a_a1
-- name    : WilliamsonShmoys.planar_supergraph_edge_count_lower__p2m_ce0752f6_2cc0_436b_9908_f6f14786777a_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T00:51:32.099162+00:00
-- url     : https://prove2.me/theorems/4efb3040-0ad8-4d1f-b560-f99843ee3860
-- title:
--   Planar supergraph edge-count lower bound
-- statement:
--   Every graph with a crossing-free drawing on at least three vertices has a drawable supergraph on the same vertex type with at least 3|V|−6 edges. This isolates the augmentation and planar edge-count argument; maximality of the original graph is not assumed.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_supergraph_edge_count_lower__p2m_ce0752f6_2cc0_436b_9908_f6f14786777a_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V)
    (hDraw : WilliamsonShmoys.HasPlanarDrawingOn M)
    (hCard : 3 <= Fintype.card V) :
    ∃ N : SimpleGraph V, M ≤ N ∧
      WilliamsonShmoys.HasPlanarDrawingOn N ∧
      3 * Fintype.card V <= N.edgeSet.ncard + 6 := by sorry
