-- Prove2me | Theorems.hex_c3.hex_92.Thm_WilliamsonShmoys_maximal_planar_drawing_has_exact_edge_count__p2m_7c31868e_1a48_4873_9b3b_c3421781b09b_a1
-- name    : WilliamsonShmoys.maximal_planar_drawing_has_exact_edge_count__p2m_7c31868e_1a48_4873_9b3b_c3421781b09b_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T23:54:44.439761+00:00
-- url     : https://prove2.me/theorems/c39276d2-5642-44b6-8869-8a52171f67f2
-- title:
--   A maximal drawable graph has the triangulation edge count
-- statement:
--   If a finite drawable graph on at least three vertices admits no strictly larger drawable simple graph on the same vertex set, then its edge count is `3|V| - 6`. A proof route is to show maximality forces a connected plane embedding with triangular faces, then apply Euler’s formula and count face-edge incidences. The lower bound of three vertices is needed for this triangulation count.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_drawing_has_exact_edge_count__p2m_7c31868e_1a48_4873_9b3b_c3421781b09b_a1 {V : Type} [Fintype V] [LinearOrder V] (K : SimpleGraph V) (hDraw : WilliamsonShmoys.HasPlanarDrawingOn K) (hMax : ∀ L : SimpleGraph V, K ≤ L → WilliamsonShmoys.HasPlanarDrawingOn L → L = K) (hV : 3 ≤ Fintype.card V) : K.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
