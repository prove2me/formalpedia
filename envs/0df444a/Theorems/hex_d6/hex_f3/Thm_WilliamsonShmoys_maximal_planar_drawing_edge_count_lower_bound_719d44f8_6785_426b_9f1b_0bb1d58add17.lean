-- Prove2me | Theorems.hex_d6.hex_f3.Thm_WilliamsonShmoys_maximal_planar_drawing_edge_count_lower_bound_719d44f8_6785_426b_9f1b_0bb1d58add17
-- name    : WilliamsonShmoys.maximal_planar_drawing_edge_count_lower_bound_719d44f8_6785_426b_9f1b_0bb1d58add17
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T03:22:22.18018+00:00
-- url     : https://prove2.me/theorems/d6f329bc-fe67-4db7-a7dc-575a29237fd0
-- title:
--   Maximal drawable graphs meet the planar edge bound
-- statement:
--   A drawable graph on at least three vertices that has no strictly larger drawable supergraph on the same vertex type has at least 3|V| − 6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

theorem WilliamsonShmoys.maximal_planar_drawing_edge_count_lower_bound_719d44f8_6785_426b_9f1b_0bb1d58add17
    {V : Type} [Fintype V] [LinearOrder V]
    (P : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hP : WilliamsonShmoys.HasPlanarDrawingOn P)
    (hmax : ∀ Q : SimpleGraph V, P ≤ Q → WilliamsonShmoys.HasPlanarDrawingOn Q → Q ≤ P) :
    3 * Fintype.card V - 6 ≤ P.edgeSet.ncard := by sorry
