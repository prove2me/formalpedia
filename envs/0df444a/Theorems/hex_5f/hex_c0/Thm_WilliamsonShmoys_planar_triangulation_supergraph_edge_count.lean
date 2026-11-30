-- Prove2me | Theorems.hex_5f.hex_c0.Thm_WilliamsonShmoys_planar_triangulation_supergraph_edge_count
-- name    : WilliamsonShmoys.planar_triangulation_supergraph_edge_count
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T06:18:57.342442+00:00
-- url     : https://prove2.me/theorems/5fc0d479-0594-405c-979a-a8d7db70768b
-- title:
--   Drawable planar completion with the planar edge count
-- statement:
--   Every drawable simple graph on a finite linearly ordered vertex type with at least three vertices is a subgraph of a drawable graph on the same vertex type having exactly $3|V|-6$ edges. This is the triangulation-completion and Euler-counting step; the parent’s maximality hypothesis then identifies the completion with the original graph.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_triangulation_supergraph_edge_count
    {V : Type} [Fintype V] [LinearOrder V]
    (S : SimpleGraph V)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn S)
    (hV : 3 <= Fintype.card V) :
    ∃ T : SimpleGraph V,
      (∀ {u v}, S.Adj u v → T.Adj u v) ∧
      WilliamsonShmoys.HasPlanarDrawingOn T ∧
      T.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
