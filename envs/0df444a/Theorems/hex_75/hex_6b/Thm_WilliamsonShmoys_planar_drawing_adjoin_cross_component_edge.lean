-- Prove2me | Theorems.hex_75.hex_6b.Thm_WilliamsonShmoys_planar_drawing_adjoin_cross_component_edge
-- name    : WilliamsonShmoys.planar_drawing_adjoin_cross_component_edge
-- status  : Open
-- author  : @Eyal1990
-- created : 2026-10-27T14:49:59.582108+00:00
-- url     : https://prove2.me/theorems/756bcacb-0b00-4675-a101-348825ebed64
-- title:
--   Add a planar edge between disconnected vertices
-- statement:
--   For a finite ordered vertex type, if a graph has a crossing-free drawing and two distinct vertices lie in different connected components, it has a planar supergraph on the same vertices containing a direct edge between them. The child isolates the geometric extension step; the parent turns that edge into the required path.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_drawing_adjoin_cross_component_edge
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hdraw : WilliamsonShmoys.HasPlanarDrawingOn G)
    (u v : V) (huv : u ≠ v)
    (hnot : ¬ Relation.ReflTransGen G.Adj u v) :
    ∃ H : SimpleGraph V, G ≤ H ∧ WilliamsonShmoys.HasPlanarDrawingOn H ∧
      H.Adj u v := by
  sorry
