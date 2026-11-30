-- Prove2me | Theorems.hex_6a.hex_62.Thm_WilliamsonShmoys_planarDrawing_disconnected_complement_arc__p2m_28a8d91f_acdb_4d70_bde6_d0e0f7e29c29_a1
-- name    : WilliamsonShmoys.planarDrawing_disconnected_complement_arc__p2m_28a8d91f_acdb_4d70_bde6_d0e0f7e29c29_a1
-- status  : Open
-- author  : @Eyal1990
-- created : 2026-10-30T00:44:15.560785+00:00
-- url     : https://prove2.me/theorems/6a622dd5-43ee-4f6f-8030-5cf16ee40909
-- title:
--   A disconnected planar drawing has an avoiding joining arc
-- statement:
--   For any crossing-free drawing of a nonempty disconnected finite graph, find an ordered pair of distinct nonadjacent vertices and a continuous injective arc between their positions whose interior avoids every vertex and every drawn edge.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false
open WilliamsonShmoys

theorem WilliamsonShmoys.planarDrawing_disconnected_complement_arc__p2m_28a8d91f_acdb_4d70_bde6_d0e0f7e29c29_a1 {V : Type} [Fintype V] [LinearOrder V] (H : SimpleGraph V) (p : V → ℝ × ℝ) (arc : V → V → ℝ → ℝ × ℝ) (hp : Function.Injective p ∧ (∀ u v, u < v → H.Adj u v → ContinuousOn (arc u v) (Set.Icc 0 1) ∧ Set.InjOn (arc u v) (Set.Icc 0 1) ∧ arc u v 0 = p u ∧ arc u v 1 = p v ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, arc u v t ≠ p w) ∧ (∀ u v x y, u < v → x < y → H.Adj u v → H.Adj x y → (u, v) ≠ (x, y) → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, arc u v t = arc x y s → (t = 0 ∨ t = 1) ∧ (s = 0 ∨ s = 1))) (hV : 0 < Fintype.card V) (hDisconnected : ¬ H.Connected) : ∃ u v : V, ∃ gamma : ℝ → ℝ × ℝ, u < v ∧ ¬ H.Adj u v ∧ ContinuousOn gamma (Set.Icc 0 1) ∧ Set.InjOn gamma (Set.Icc 0 1) ∧ gamma 0 = p u ∧ gamma 1 = p v ∧ (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, gamma t ≠ p w) ∧ (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x y, x < y → H.Adj x y → ∀ s ∈ Set.Icc (0 : ℝ) 1, gamma t ≠ arc x y s) := by sorry
