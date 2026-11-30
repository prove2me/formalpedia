-- Prove2me | Theorems.hex_72.hex_c2.Thm_WilliamsonShmoys_maximal_planar_drawing_has_exact_edge_count__p2m_bcf9fc22_a10c_472d_8ae6_0fdb1da6c723_a1
-- name    : WilliamsonShmoys.maximal_planar_drawing_has_exact_edge_count__p2m_bcf9fc22_a10c_472d_8ae6_0fdb1da6c723_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-31T22:00:50.801578+00:00
-- url     : https://prove2.me/theorems/72c268f3-7cc5-487f-ad8b-d5f36984db50
-- title:
--   Edge count of a maximal drawable graph
-- statement:
--   An inclusion-maximal drawable finite simple graph with at least three vertices has exactly three times its vertex count minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_drawing_has_exact_edge_count__p2m_bcf9fc22_a10c_472d_8ae6_0fdb1da6c723_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (L : SimpleGraph V)
    (hL : WilliamsonShmoys.HasPlanarDrawingOn L)
    (hmax : ∀ M : SimpleGraph V,
      WilliamsonShmoys.HasPlanarDrawingOn M →
      (∀ u v, L.Adj u v → M.Adj u v) →
      ∀ u v, M.Adj u v → L.Adj u v)
    (hcard : 3 ≤ Fintype.card V) :
    3 * Fintype.card V = L.edgeSet.ncard + 6 := by sorry
