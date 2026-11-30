-- Prove2me | Theorems.hex_94.hex_b2.Thm_WilliamsonShmoys_maximal_planar_euler__p2m_cc582279_bd81_4049_86d4_e111019c4e0a_a1
-- name    : WilliamsonShmoys.maximal_planar_euler__p2m_cc582279_bd81_4049_86d4_e111019c4e0a_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T12:41:53.02797+00:00
-- url     : https://prove2.me/theorems/94b2658e-3d64-4438-98d8-178270c14d77
-- title:
--   Euler face count for a maximal drawable graph
-- statement:
--   A maximal drawable finite graph on at least three vertices has a natural number face count satisfying Euler’s equation. Prove this by obtaining connectedness from maximality and applying Euler’s formula to the resulting plane embedding.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_euler__p2m_cc582279_bd81_4049_86d4_e111019c4e0a_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hmax : ∀ L : SimpleGraph V, K.edgeSet ⊂ L.edgeSet →
      ¬ WilliamsonShmoys.HasPlanarDrawingOn L)
    (hV : 3 ≤ Fintype.card V) :
    ∃ f : ℕ, Fintype.card V + f = K.edgeSet.ncard + 2 := by sorry
