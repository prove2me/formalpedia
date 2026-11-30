-- Prove2me | Theorems.hex_a6.hex_27.Thm_WilliamsonShmoys_maximal_planar_drawing_euler_edge_count_776f5703
-- name    : WilliamsonShmoys.maximal_planar_drawing_euler_edge_count_776f5703
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T07:06:26.993678+00:00
-- url     : https://prove2.me/theorems/a62767df-bde8-47ae-8fd3-7d6d697f9d5d
-- title:
--   Edge count of a maximal planar drawing
-- statement:
--   A maximal planar graph on at least three vertices has exactly 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_drawing_euler_edge_count_776f5703 {V : Type} [Fintype V] [LinearOrder V] (K : SimpleGraph V) (hV : 3 ≤ Fintype.card V) (hK : WilliamsonShmoys.HasPlanarDrawingOn K) (hmax : ∀ L : SimpleGraph V, K ≤ L → WilliamsonShmoys.HasPlanarDrawingOn L → L = K) : K.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
