-- Prove2me | Theorems.hex_ca.hex_7e.Thm_WilliamsonShmoys_maximal_planar_graph_edge_count_lower_bound_af1db6be
-- name    : WilliamsonShmoys.maximal_planar_graph_edge_count_lower_bound_af1db6be
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T04:59:10.129467+00:00
-- url     : https://prove2.me/theorems/ca7e6fd9-329c-4a7b-8960-53458837f091
-- title:
--   Maximal drawable graphs meet the planar edge bound
-- statement:
--   A drawable graph maximal among drawable graphs on the same vertex type, with at least three vertices, has at least 3|V|−6 edges. A proof route is to extend its embedding to a triangulation using only the existing vertices, apply Euler’s formula to that triangulation, and use maximality to show the extension is K itself. For |V| = 3 this forces the triangle; the proof must retain the same-vertex-set restriction throughout.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_graph_edge_count_lower_bound_af1db6be {V : Type} [Fintype V] [LinearOrder V] (K : SimpleGraph V) (hV : 3 <= Fintype.card V) (hK : WilliamsonShmoys.HasPlanarDrawingOn K) (hmax : forall L : SimpleGraph V, K <= L -> WilliamsonShmoys.HasPlanarDrawingOn L -> L = K) : 3 * Fintype.card V - 6 <= K.edgeSet.ncard := by sorry
