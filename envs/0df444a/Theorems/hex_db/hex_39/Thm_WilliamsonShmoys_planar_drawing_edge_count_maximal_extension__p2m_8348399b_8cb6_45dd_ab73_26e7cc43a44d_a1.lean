-- Prove2me | Theorems.hex_db.hex_39.Thm_WilliamsonShmoys_planar_drawing_edge_count_maximal_extension__p2m_8348399b_8cb6_45dd_ab73_26e7cc43a44d_a1
-- name    : WilliamsonShmoys.planar_drawing_edge_count_maximal_extension__p2m_8348399b_8cb6_45dd_ab73_26e7cc43a44d_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T12:40:36.396519+00:00
-- url     : https://prove2.me/theorems/db3907fa-cf67-46ea-9385-43b8ffa0c261
-- title:
--   Extend a drawable graph to a maximal planar edge count
-- statement:
--   Every drawable simple graph on at least three vertices is a subgraph of a drawable simple graph on the same vertices having exactly 3|V|−6 edges. This isolates the topological extension and Euler-counting work; once proved, edge-set monotonicity yields the target.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_drawing_edge_count_maximal_extension__p2m_8348399b_8cb6_45dd_ab73_26e7cc43a44d_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V) (hM : WilliamsonShmoys.HasPlanarDrawingOn M)
    (hCard : 3 ≤ Fintype.card V) :
    ∃ H : SimpleGraph V,
      M.edgeSet ⊆ H.edgeSet ∧
      H.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
