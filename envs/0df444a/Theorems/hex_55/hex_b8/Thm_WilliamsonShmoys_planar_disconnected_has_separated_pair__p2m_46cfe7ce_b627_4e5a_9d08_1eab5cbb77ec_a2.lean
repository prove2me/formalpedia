-- Prove2me | Theorems.hex_55.hex_b8.Thm_WilliamsonShmoys_planar_disconnected_has_separated_pair__p2m_46cfe7ce_b627_4e5a_9d08_1eab5cbb77ec_a2
-- name    : WilliamsonShmoys.planar_disconnected_has_separated_pair__p2m_46cfe7ce_b627_4e5a_9d08_1eab5cbb77ec_a2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T17:29:27.326005+00:00
-- url     : https://prove2.me/theorems/55b83111-236b-4fa2-8a0d-a75c539b5605
-- title:
--   A disconnected graph has an unreachable nonadjacent pair
-- statement:
--   If a finite graph with at least three vertices is disconnected, it has two vertices that are neither reachable from one another nor adjacent.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

set_option autoImplicit false

theorem WilliamsonShmoys.planar_disconnected_has_separated_pair__p2m_46cfe7ce_b627_4e5a_9d08_1eab5cbb77ec_a2
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V)
    (hdis : ¬ M.Connected) :
    ∃ u v : V, ¬ M.Reachable u v ∧ ¬ M.Adj u v := by sorry
