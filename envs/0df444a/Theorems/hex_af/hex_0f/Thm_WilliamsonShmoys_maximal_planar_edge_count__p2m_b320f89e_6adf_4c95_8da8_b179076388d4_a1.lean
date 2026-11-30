-- Prove2me | Theorems.hex_af.hex_0f.Thm_WilliamsonShmoys_maximal_planar_edge_count__p2m_b320f89e_6adf_4c95_8da8_b179076388d4_a1
-- name    : WilliamsonShmoys.maximal_planar_edge_count__p2m_b320f89e_6adf_4c95_8da8_b179076388d4_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T05:00:55.228545+00:00
-- url     : https://prove2.me/theorems/af0f6ad0-e91f-4e1d-807a-6fee52b1b3e0
-- title:
--   Edge count of an inclusion-maximal drawable graph
-- statement:
--   A drawable finite simple graph on at least three vertices that has no strictly larger drawable supergraph on the same vertices has exactly 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_edge_count__p2m_b320f89e_6adf_4c95_8da8_b179076388d4_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V)
    (hN : WilliamsonShmoys.HasPlanarDrawingOn N)
    (hCard : 3 <= Fintype.card V)
    (hmax : forall K : SimpleGraph V,
      N <= K -> WilliamsonShmoys.HasPlanarDrawingOn K -> K <= N) :
    N.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
