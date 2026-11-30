-- Prove2me | Theorems.hex_7b.hex_71.Thm_WilliamsonShmoys_maximal_planar_graph_edge_count__p2m_2cd0a648_3850_4669_bbb5_b62598f0c8b2_a1
-- name    : WilliamsonShmoys.maximal_planar_graph_edge_count__p2m_2cd0a648_3850_4669_bbb5_b62598f0c8b2_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T16:43:34.404397+00:00
-- url     : https://prove2.me/theorems/7b71df04-d9fa-431d-9970-a3959e705ba4
-- title:
--   Edge count of a maximal drawn graph
-- statement:
--   A graph with the specified drawing that is maximal among drawn supergraphs on its vertex set has exactly three times its vertex count minus six edges, when the vertex count is at least three.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_graph_edge_count__p2m_2cd0a648_3850_4669_bbb5_b62598f0c8b2_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) (hcard : 3 ≤ Fintype.card V)
    (hplanar : HasPlanarDrawingOn H)
    (hmax : ∀ K : SimpleGraph V, H ≤ K → HasPlanarDrawingOn K → K = H) :
    H.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
