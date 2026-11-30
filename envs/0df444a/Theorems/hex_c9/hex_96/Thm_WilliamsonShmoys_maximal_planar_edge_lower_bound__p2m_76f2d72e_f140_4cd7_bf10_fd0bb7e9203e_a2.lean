-- Prove2me | Theorems.hex_c9.hex_96.Thm_WilliamsonShmoys_maximal_planar_edge_lower_bound__p2m_76f2d72e_f140_4cd7_bf10_fd0bb7e9203e_a2
-- name    : WilliamsonShmoys.maximal_planar_edge_lower_bound__p2m_76f2d72e_f140_4cd7_bf10_fd0bb7e9203e_a2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T02:25:44.725627+00:00
-- url     : https://prove2.me/theorems/c996decd-a3a2-408a-aa7c-25c4f85a8988
-- title:
--   Maximal drawable graphs attain the planar edge bound
-- statement:
--   A drawable simple graph on at least three vertices with no drawable strict supergraph on the same vertices has at least 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open scoped BigOperators

theorem WilliamsonShmoys.maximal_planar_edge_lower_bound__p2m_76f2d72e_f140_4cd7_bf10_fd0bb7e9203e_a2
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) (hcard : 3 ≤ Fintype.card V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hmax : ∀ K : SimpleGraph V, H ≤ K →
      WilliamsonShmoys.HasPlanarDrawingOn K → K = H) :
    3 * Fintype.card V - 6 ≤ H.edgeSet.ncard := by sorry
