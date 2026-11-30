-- Prove2me | Theorems.hex_c2.hex_98.Thm_WilliamsonShmoys_maximal_drawable_graph_edge_count__p2m_642d3dbe_c8d0_469e_ba26_5e9db8ed7bc7_a1
-- name    : WilliamsonShmoys.maximal_drawable_graph_edge_count__p2m_642d3dbe_c8d0_469e_ba26_5e9db8ed7bc7_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T07:49:34.002996+00:00
-- url     : https://prove2.me/theorems/c298a3e1-504a-4c1d-8a31-03ab929cfe86
-- title:
--   Edge count of a maximal drawable graph
-- statement:
--   A drawable simple graph on at least three vertices that has no proper drawable supergraph on those vertices has exactly 3n−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_drawable_graph_edge_count__p2m_642d3dbe_c8d0_469e_ba26_5e9db8ed7bc7_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (P : SimpleGraph V)
    (hDraw : WilliamsonShmoys.HasPlanarDrawingOn P)
    (hMax : ∀ Q : SimpleGraph V, P ≤ Q → WilliamsonShmoys.HasPlanarDrawingOn Q → Q = P)
    (hCard : 3 ≤ Fintype.card V) :
    P.edgeSet.ncard = 3 * Fintype.card V - 6 := by
  sorry
