-- Prove2me | Theorems.hex_d1.hex_16.Thm_WilliamsonShmoys_maximal_planar_edge_count_f663d05c
-- name    : WilliamsonShmoys.maximal_planar_edge_count_f663d05c
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T00:26:02.253594+00:00
-- url     : https://prove2.me/theorems/d1161ee1-965a-4492-81b5-58e43ed6639e
-- title:
--   An inclusion-maximal planar graph has the triangulation edge count
-- statement:
--   A planar graph on at least three vertices that has no strictly larger planar supergraph on the same vertices has exactly three times its vertex count minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_edge_count_f663d05c
    {V : Type} [Fintype V] [LinearOrder V]
    (L : SimpleGraph V)
    (hL : WilliamsonShmoys.HasPlanarDrawingOn L)
    (hV : 3 ≤ Fintype.card V)
    (hmax : ∀ K : SimpleGraph V,
      (∀ ⦃u v⦄, L.Adj u v → K.Adj u v) →
      WilliamsonShmoys.HasPlanarDrawingOn K → K = L) :
    L.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
