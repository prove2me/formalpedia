-- Prove2me | Theorems.hex_b4.hex_69.Thm_WilliamsonShmoys_maximal_planar_edge_count__p2m_15067ae2_6164_4683_8340_3852ef322251_a1
-- name    : WilliamsonShmoys.maximal_planar_edge_count__p2m_15067ae2_6164_4683_8340_3852ef322251_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T01:59:03.576564+00:00
-- url     : https://prove2.me/theorems/b4696467-bd7a-4833-91a4-199ab5144504
-- title:
--   Edge count of a maximal drawable graph
-- statement:
--   A drawable graph on at least three vertices that has no proper drawable supergraph on the same vertices has exactly three times the number of vertices minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_edge_count__p2m_15067ae2_6164_4683_8340_3852ef322251_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hplanar : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hmax : ∀ L : SimpleGraph V,
      WilliamsonShmoys.HasPlanarDrawingOn L → K <= L → K = L)
    (hcard : 3 <= Fintype.card V) :
    K.edgeSet.ncard + 6 = 3 * Fintype.card V := by
  sorry
