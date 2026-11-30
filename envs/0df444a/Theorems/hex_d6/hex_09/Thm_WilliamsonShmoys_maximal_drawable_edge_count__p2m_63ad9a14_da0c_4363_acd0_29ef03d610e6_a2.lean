-- Prove2me | Theorems.hex_d6.hex_09.Thm_WilliamsonShmoys_maximal_drawable_edge_count__p2m_63ad9a14_da0c_4363_acd0_29ef03d610e6_a2
-- name    : WilliamsonShmoys.maximal_drawable_edge_count__p2m_63ad9a14_da0c_4363_acd0_29ef03d610e6_a2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T08:09:33.275801+00:00
-- url     : https://prove2.me/theorems/d609182c-5b53-49cf-bf61-f0fd403543f8
-- title:
--   Edge count of an edge-maximal drawable graph
-- statement:
--   A drawable simple graph on at least three vertices that has no strictly larger drawable supergraph has exactly $3|V|-6$ edges. The remaining work is to derive connectedness and triangular faces from maximality and formalize Euler's formula for the drawing.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_drawable_edge_count__p2m_63ad9a14_da0c_4363_acd0_29ef03d610e6_a2
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V) (dM : DecidableRel M.Adj)
    (hM : WilliamsonShmoys.HasPlanarDrawingOn M)
    (hn : 3 <= Fintype.card V)
    (hmax : ∀ N : SimpleGraph V,
      WilliamsonShmoys.HasPlanarDrawingOn N →
      M ≤ N →
      N = M) :
    M.edgeFinset.card = 3 * Fintype.card V - 6 := by
  sorry
