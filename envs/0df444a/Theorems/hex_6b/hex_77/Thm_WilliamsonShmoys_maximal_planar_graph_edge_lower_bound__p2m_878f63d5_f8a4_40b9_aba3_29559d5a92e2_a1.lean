-- Prove2me | Theorems.hex_6b.hex_77.Thm_WilliamsonShmoys_maximal_planar_graph_edge_lower_bound__p2m_878f63d5_f8a4_40b9_aba3_29559d5a92e2_a1
-- name    : WilliamsonShmoys.maximal_planar_graph_edge_lower_bound__p2m_878f63d5_f8a4_40b9_aba3_29559d5a92e2_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T23:44:55.111368+00:00
-- url     : https://prove2.me/theorems/6b7711e4-b9bd-45fe-bdd4-f3ee71861e0d
-- title:
--   Maximal planar graph edge lower bound
-- statement:
--   A drawable simple graph on at least three vertices that is maximal among drawable supergraphs on the same vertex type has at least 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
set_option autoImplicit false
open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_graph_edge_lower_bound__p2m_878f63d5_f8a4_40b9_aba3_29559d5a92e2_a1 {V : Type} [Fintype V] [LinearOrder V] (M : SimpleGraph V)
    (hM : HasPlanarDrawingOn M) (hV : 3 ≤ Fintype.card V)
    (hMax : ∀ N : SimpleGraph V, M ≤ N → HasPlanarDrawingOn N → N ≤ M) :
    3 * Fintype.card V - 6 ≤ M.edgeSet.ncard := by
  sorry
