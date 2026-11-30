-- Prove2me | Theorems.hex_9d.hex_40.Thm_WilliamsonShmoys_planar_drawing_euler_characteristic__p2m_65ab6751_44c7_4f7b_9c23_635d7bea81b3_a2
-- name    : WilliamsonShmoys.planar_drawing_euler_characteristic__p2m_65ab6751_44c7_4f7b_9c23_635d7bea81b3_a2
-- status  : Open
-- author  : @Eyal1990
-- created : 2026-10-29T21:32:24.49483+00:00
-- url     : https://prove2.me/theorems/9d408957-15e6-4e68-8ffa-1c16b558c19d
-- title:
--   Euler formula for faces of a disconnected planar drawing
-- statement:
--   For a finite graph drawing satisfying the target’s injectivity, continuity, vertex-avoidance, and noncrossing hypotheses, if the complement has finitely many faces, the number of vertices plus faces equals the number of edges plus the number of graph connected components plus one. This is the Euler formula for a possibly disconnected plane drawing.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_5d.hex_1d.Def_WilliamsonShmoys_PlanarDrawingFaces__p2m_1080ccf9_69ad_46ce_852f_7faab6d5860a_a9
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card

theorem WilliamsonShmoys.planar_drawing_euler_characteristic__p2m_65ab6751_44c7_4f7b_9c23_635d7bea81b3_a2
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (p : V → ℝ × ℝ) (arc : V → V → ℝ → ℝ × ℝ)
    (hp : Function.Injective p)
    (ha : ∀ u v, u < v → G.Adj u v →
      ContinuousOn (arc u v) (Set.Icc 0 1) ∧
      Set.InjOn (arc u v) (Set.Icc 0 1) ∧
      arc u v 0 = p u ∧ arc u v 1 = p v ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, arc u v t ≠ p w)
    (hi : ∀ u v x y, u < v → x < y → G.Adj u v → G.Adj x y →
      (u, v) ≠ (x, y) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ s ∈ Set.Icc (0 : ℝ) 1, arc u v t = arc x y s →
          (t = 0 ∨ t = 1) ∧ (s = 0 ∨ s = 1))
    (hfaces : Finite (WilliamsonShmoys_PlanarDrawingFaces__p2m_1080ccf9_69ad_46ce_852f_7faab6d5860a_a9 G p arc)) :
    Fintype.card V + Nat.card (WilliamsonShmoys_PlanarDrawingFaces__p2m_1080ccf9_69ad_46ce_852f_7faab6d5860a_a9 G p arc) =
      G.edgeSet.ncard + Nat.card G.ConnectedComponent + 1 := by sorry
