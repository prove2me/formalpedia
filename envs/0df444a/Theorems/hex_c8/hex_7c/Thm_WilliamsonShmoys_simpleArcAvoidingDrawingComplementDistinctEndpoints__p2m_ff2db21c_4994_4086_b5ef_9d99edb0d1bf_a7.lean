-- Prove2me | Theorems.hex_c8.hex_7c.Thm_WilliamsonShmoys_simpleArcAvoidingDrawingComplementDistinctEndpoints__p2m_ff2db21c_4994_4086_b5ef_9d99edb0d1bf_a7
-- name    : WilliamsonShmoys.simpleArcAvoidingDrawingComplementDistinctEndpoints__p2m_ff2db21c_4994_4086_b5ef_9d99edb0d1bf_a7
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T05:38:31.48869+00:00
-- url     : https://prove2.me/theorems/c87c3c00-b1b8-447c-b699-4692a3a46853
-- title:
--   Simplify a path in the drawing complement with distinct endpoints
-- statement:
--   For a continuous path between distinct vertex locations whose interior avoids every vertex and every drawn edge, produce a continuous injective path with the same endpoints and the same interior avoidance. This child isolates the planar path-simplification obligation; extracting an arc from the original path image and transferring avoidance is a possible proof route, and remains the core work.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.simpleArcAvoidingDrawingComplementDistinctEndpoints__p2m_ff2db21c_4994_4086_b5ef_9d99edb0d1bf_a7
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (p : V → ℝ × ℝ) (arc : V → V → ℝ → ℝ × ℝ)
    (hp : Function.Injective p)
    (u v : V) (huv : u < v)
    (gamma : ℝ → ℝ × ℝ)
    (hcont : ContinuousOn gamma (Set.Icc 0 1))
    (hzero : gamma 0 = p u) (hone : gamma 1 = p v)
    (havoidV : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, gamma t ≠ p w)
    (havoidE : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x y, x < y → G.Adj x y →
      ∀ s ∈ Set.Icc 0 1, gamma t ≠ arc x y s) :
    ∃ delta : ℝ → ℝ × ℝ,
      ContinuousOn delta (Set.Icc 0 1) ∧
      Set.InjOn delta (Set.Icc 0 1) ∧
      delta 0 = p u ∧ delta 1 = p v ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, delta t ≠ p w) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x y, x < y → G.Adj x y →
        ∀ s ∈ Set.Icc 0 1, delta t ≠ arc x y s) := by sorry
