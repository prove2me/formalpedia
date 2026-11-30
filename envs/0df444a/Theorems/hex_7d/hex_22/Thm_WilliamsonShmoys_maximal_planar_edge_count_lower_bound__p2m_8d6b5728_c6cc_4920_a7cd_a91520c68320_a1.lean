-- Prove2me | Theorems.hex_7d.hex_22.Thm_WilliamsonShmoys_maximal_planar_edge_count_lower_bound__p2m_8d6b5728_c6cc_4920_a7cd_a91520c68320_a1
-- name    : WilliamsonShmoys.maximal_planar_edge_count_lower_bound__p2m_8d6b5728_c6cc_4920_a7cd_a91520c68320_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-31T21:29:47.137952+00:00
-- url     : https://prove2.me/theorems/7d22c919-3efe-4469-8040-ed9baa851075
-- title:
--   Maximal planar edge count lower bound
-- statement:
--   A drawable simple graph on at least three vertices that has no proper drawable edge extension on the same vertices has at least 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_edge_count_lower_bound__p2m_8d6b5728_c6cc_4920_a7cd_a91520c68320_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V) (dN : DecidableRel N.Adj)
    (hN : WilliamsonShmoys.HasPlanarDrawingOn N)
    (hcard : 3 <= Fintype.card V)
    (hmax : ∀ (K : SimpleGraph V) (dK : DecidableRel K.Adj),
      WilliamsonShmoys.HasPlanarDrawingOn K →
      N.edgeFinset ⊆ K.edgeFinset →
      K.edgeFinset ⊆ N.edgeFinset) :
    3 * Fintype.card V - 6 <= N.edgeFinset.card := by sorry
