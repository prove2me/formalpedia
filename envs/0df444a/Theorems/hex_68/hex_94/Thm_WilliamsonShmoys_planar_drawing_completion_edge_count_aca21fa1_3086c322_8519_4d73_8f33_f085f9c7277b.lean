-- Prove2me | Theorems.hex_68.hex_94.Thm_WilliamsonShmoys_planar_drawing_completion_edge_count_aca21fa1_3086c322_8519_4d73_8f33_f085f9c7277b
-- name    : WilliamsonShmoys.planar_drawing_completion_edge_count_aca21fa1_3086c322_8519_4d73_8f33_f085f9c7277b
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T17:43:39.00242+00:00
-- url     : https://prove2.me/theorems/6894e1e7-d364-4050-9fb1-0934c2ec3838
-- title:
--   Drawable planar completion with maximal edge count
-- statement:
--   Every drawable simple graph on a finite linearly ordered vertex type with at least three vertices has a drawable supergraph on the same vertices with exactly 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_drawing_completion_edge_count_aca21fa1_3086c322_8519_4d73_8f33_f085f9c7277b
    {V : Type} [Fintype V] [LinearOrder V]
    (Z : SimpleGraph V)
    (hZ : HasPlanarDrawingOn Z)
    (hCard : 3 <= Fintype.card V) :
    ∃ W : SimpleGraph V,
      HasPlanarDrawingOn W ∧
      (∀ u v, Z.Adj u v → W.Adj u v) ∧
      (W.edgeSet.ncard : Int) = 3 * (Fintype.card V : Int) - 6 := by sorry
