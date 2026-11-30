-- Prove2me | Theorems.hex_85.hex_34.Thm_WilliamsonShmoys_maximal_planar_edge_lower_bound__p2m_0869a5fc_4e7b_4b4a_9c67_2dc00ff9ed2f_a1
-- name    : WilliamsonShmoys.maximal_planar_edge_lower_bound__p2m_0869a5fc_4e7b_4b4a_9c67_2dc00ff9ed2f_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T00:18:49.116984+00:00
-- url     : https://prove2.me/theorems/85349ab1-c6ef-46c3-ac33-c15eeda728ae
-- title:
--   Maximal planar graph edge lower bound
-- statement:
--   An inclusion-maximal graph under drawable edge additions, on at least three vertices, has at least three times its number of vertices minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_edge_lower_bound__p2m_0869a5fc_4e7b_4b4a_9c67_2dc00ff9ed2f_a1 {V : Type} [Fintype V] [LinearOrder V]
    (U : SimpleGraph V) (hU : HasPlanarDrawingOn U)
    (hmax : ∀ W : SimpleGraph V, U.edgeSet ⊆ W.edgeSet →
      HasPlanarDrawingOn W → U.edgeSet = W.edgeSet)
    (hV : 3 ≤ Fintype.card V) :
    3 * Fintype.card V - 6 ≤ U.edgeSet.ncard := by
  sorry
