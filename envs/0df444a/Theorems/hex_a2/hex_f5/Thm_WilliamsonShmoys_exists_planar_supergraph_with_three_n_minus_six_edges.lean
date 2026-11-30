-- Prove2me | Theorems.hex_a2.hex_f5.Thm_WilliamsonShmoys_exists_planar_supergraph_with_three_n_minus_six_edges
-- name    : WilliamsonShmoys.exists_planar_supergraph_with_three_n_minus_six_edges
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T23:19:30.868591+00:00
-- url     : https://prove2.me/theorems/a2f52d9b-6169-470c-ae48-de76a02b2a86
-- title:
--   Planar supergraph with the triangulation edge count
-- statement:
--   Every graph with a crossing-free drawing on a finite ordered vertex type of size at least three is a subgraph of a graph on the same vertices that also has such a drawing and has exactly 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.exists_planar_supergraph_with_three_n_minus_six_edges
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hDraw : WilliamsonShmoys.HasPlanarDrawingOn K) :
    ∃ L : SimpleGraph V,
      K.edgeSet ⊆ L.edgeSet ∧
      WilliamsonShmoys.HasPlanarDrawingOn L ∧
      L.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
