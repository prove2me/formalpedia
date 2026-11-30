-- Prove2me | Theorems.hex_8f.hex_94.Thm_WilliamsonShmoys_maximal_drawable_edge_count_6daa1fb6
-- name    : WilliamsonShmoys.maximal_drawable_edge_count_6daa1fb6
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T16:08:36.255572+00:00
-- url     : https://prove2.me/theorems/8f94bd0a-3261-4356-9edf-42da88ecbf55
-- title:
--   A maximal drawable graph reaches the planar edge bound
-- statement:
--   A drawable simple graph on at least three vertices that has no strict drawable supergraph has exactly 3|V| − 6 edges. The statement includes the three-vertex boundary case.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_drawable_edge_count_6daa1fb6
    {V : Type} [Fintype V] [LinearOrder V]
    (Y : SimpleGraph V)
    (hY : HasPlanarDrawingOn Y)
    (hMax : ∀ Z : SimpleGraph V, HasPlanarDrawingOn Z →
      (∀ u v, Y.Adj u v → Z.Adj u v) → Z = Y)
    (hCard : 3 <= Fintype.card V) :
    (Y.edgeSet.ncard : Int) = 3 * (Fintype.card V : Int) - 6 := by sorry
