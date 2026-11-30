-- Prove2me | Theorems.hex_7f.hex_aa.Thm_WilliamsonShmoys_edge_count_of_edge_maximal_planar__p2m_a5cf4edc_e88b_40ef_a197_b0d2fda5eb44_a1
-- name    : WilliamsonShmoys.edge_count_of_edge_maximal_planar__p2m_a5cf4edc_e88b_40ef_a197_b0d2fda5eb44_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T09:50:52.461984+00:00
-- url     : https://prove2.me/theorems/7faa0883-91bf-4801-b0cf-9d9827720e15
-- title:
--   Edge count of an edge-maximal drawable graph
-- statement:
--   A drawable graph on at least three vertices that has no proper drawable supergraph on the same vertices has exactly three times the vertex count minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
open WilliamsonShmoys
set_option autoImplicit false

theorem WilliamsonShmoys.edge_count_of_edge_maximal_planar__p2m_a5cf4edc_e88b_40ef_a197_b0d2fda5eb44_a1 {V : Type} [Fintype V] [LinearOrder V] (L : SimpleGraph V) (hV : 3 ≤ Fintype.card V) (hDraw : HasPlanarDrawingOn L) (hMax : ∀ M : SimpleGraph V, L ≤ M → HasPlanarDrawingOn M → M = L) : L.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
