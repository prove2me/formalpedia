-- Prove2me | Theorems.hex_a6.hex_1b.Thm_WilliamsonShmoys_planar_drawing_connected_augmentation__p2m_2cf5c394_8fe3_4b96_8033_bf5d04367b46_a2
-- name    : WilliamsonShmoys.planar_drawing_connected_augmentation__p2m_2cf5c394_8fe3_4b96_8033_bf5d04367b46_a2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T02:50:50.16074+00:00
-- url     : https://prove2.me/theorems/a61b4d52-11af-49e1-8b44-bf89679ad338
-- title:
--   Connect a finite planar drawing without adding vertices
-- statement:
--   A finite graph with at least three vertices and a crossing-free drawing has a connected planar supergraph on the same vertex set.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
open WilliamsonShmoys
set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_connected_augmentation__p2m_2cf5c394_8fe3_4b96_8033_bf5d04367b46_a2 {V : Type} [Fintype V] [LinearOrder V] (L : SimpleGraph V) (hL : HasPlanarDrawingOn L) (hcard : 3 ≤ Fintype.card V) : ∃ H : SimpleGraph V, L ≤ H ∧ H.Connected ∧ HasPlanarDrawingOn H := by sorry
