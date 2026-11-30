-- Prove2me | Theorems.hex_57.hex_ba.Thm_WilliamsonShmoys_inclusion_maximal_planar_edge_count__p2m_c0cea038_5072_4638_ab37_572b27cc73e9_a1
-- name    : WilliamsonShmoys.inclusion_maximal_planar_edge_count__p2m_c0cea038_5072_4638_ab37_572b27cc73e9_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T07:04:22.26699+00:00
-- url     : https://prove2.me/theorems/57ba8428-9b4f-42ca-9cfe-16138e676737
-- title:
--   Edge count of an inclusion-maximal drawable graph
-- statement:
--   An inclusion-maximal drawable simple graph on at least three vertices has exactly three times as many vertices minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.inclusion_maximal_planar_edge_count__p2m_c0cea038_5072_4638_ab37_572b27cc73e9_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V) (hCard : 3 ≤ Fintype.card V)
    (hM : HasPlanarDrawingOn M)
    (hMax : ∀ N : SimpleGraph V, M ≤ N → HasPlanarDrawingOn N → N ≤ M) :
    M.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
