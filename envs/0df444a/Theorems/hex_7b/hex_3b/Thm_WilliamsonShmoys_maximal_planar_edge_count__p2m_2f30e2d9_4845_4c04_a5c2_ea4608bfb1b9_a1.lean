-- Prove2me | Theorems.hex_7b.hex_3b.Thm_WilliamsonShmoys_maximal_planar_edge_count__p2m_2f30e2d9_4845_4c04_a5c2_ea4608bfb1b9_a1
-- name    : WilliamsonShmoys.maximal_planar_edge_count__p2m_2f30e2d9_4845_4c04_a5c2_ea4608bfb1b9_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T23:28:47.982117+00:00
-- url     : https://prove2.me/theorems/7b3b301f-ddd2-4d8b-ac03-5e4e874e8368
-- title:
--   Edge count of an inclusion-maximal drawable graph
-- statement:
--   An inclusion-maximal drawable finite simple graph with at least three vertices has exactly 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_edge_count__p2m_2f30e2d9_4845_4c04_a5c2_ea4608bfb1b9_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hM : WilliamsonShmoys.HasPlanarDrawingOn M)
    (hmax : ∀ N : SimpleGraph V,
      Set.Subset M.edgeSet N.edgeSet →
      WilliamsonShmoys.HasPlanarDrawingOn N →
      N = M) :
    M.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
