-- Prove2me | Theorems.hex_8a.hex_0f.Thm_WilliamsonShmoys_maximal_planar_graph_has_exact_edge_count__p2m_2101673b_57bc_4880_b328_955a83448419_a3__p2m_2101673b_57bc_4880_b328_955a83448419_a4
-- name    : WilliamsonShmoys.maximal_planar_graph_has_exact_edge_count__p2m_2101673b_57bc_4880_b328_955a83448419_a3__p2m_2101673b_57bc_4880_b328_955a83448419_a4
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T11:45:28.994003+00:00
-- url     : https://prove2.me/theorems/8a0fa7e3-8c55-4972-94d0-0c634143e5ea
-- title:
--   An inclusion-maximal planar graph is connected and has the maximal planar edge count
-- statement:
--   A drawable simple graph on at least three vertices with no drawable proper supergraph on the same vertices is connected and has exactly 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_graph_has_exact_edge_count__p2m_2101673b_57bc_4880_b328_955a83448419_a3__p2m_2101673b_57bc_4880_b328_955a83448419_a4
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hV : 3 ≤ Fintype.card V)
    (hmax : ∀ K : SimpleGraph V,
      WilliamsonShmoys.HasPlanarDrawingOn K →
      H.edgeSet ⊆ K.edgeSet → K.edgeSet = H.edgeSet) :
    H.Connected ∧ H.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
