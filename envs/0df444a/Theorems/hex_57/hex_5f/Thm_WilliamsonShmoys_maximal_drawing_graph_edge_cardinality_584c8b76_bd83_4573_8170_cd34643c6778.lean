-- Prove2me | Theorems.hex_57.hex_5f.Thm_WilliamsonShmoys_maximal_drawing_graph_edge_cardinality_584c8b76_bd83_4573_8170_cd34643c6778
-- name    : WilliamsonShmoys.maximal_drawing_graph_edge_cardinality_584c8b76_bd83_4573_8170_cd34643c6778
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T00:28:53.543754+00:00
-- url     : https://prove2.me/theorems/575f3ce6-5f9b-4066-a3a7-9d4a7e3b94cf
-- title:
--   Edge count of a maximal graph with the supplied drawing
-- statement:
--   For at least three vertices, a graph maximal under planar edge addition for the supplied drawing predicate has exactly 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_drawing_graph_edge_cardinality_584c8b76_bd83_4573_8170_cd34643c6778
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hDraw : WilliamsonShmoys.HasPlanarDrawingOn M)
    (hMax : ∀ N : SimpleGraph V,
      M.edgeSet ⊆ N.edgeSet →
      WilliamsonShmoys.HasPlanarDrawingOn N →
      N.edgeSet ⊆ M.edgeSet) :
    M.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
