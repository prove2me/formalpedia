-- Prove2me | Theorems.hex_c9.hex_24.Thm_WilliamsonShmoys_maximal_planar_edge_count__p2m_e7b99952_d0a7_4658_9396_b1a5968fd530_a1
-- name    : WilliamsonShmoys.maximal_planar_edge_count__p2m_e7b99952_d0a7_4658_9396_b1a5968fd530_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T09:45:20.182981+00:00
-- url     : https://prove2.me/theorems/c924e691-b064-42cd-9f9f-84343d32d225
-- title:
--   Edge count of a maximal drawable graph
-- statement:
--   A drawable finite simple graph on at least three vertices that is maximal among drawable supergraphs on the same vertices has exactly three times the number of vertices minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_edge_count__p2m_e7b99952_d0a7_4658_9396_b1a5968fd530_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hN : WilliamsonShmoys.HasPlanarDrawingOn N)
    (hmax : ∀ M : SimpleGraph V,
      N.edgeSet ⊆ M.edgeSet →
      WilliamsonShmoys.HasPlanarDrawingOn M →
      M.edgeSet = N.edgeSet) :
    N.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
