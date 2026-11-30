-- Prove2me | Theorems.hex_c2.hex_cd.Thm_Kyprianou_Ch04_uniformWindowJumpConvergenceV1
-- name    : Kyprianou.Ch04.uniformWindowJumpConvergenceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:33:45.046128+00:00
-- url     : https://prove2.me/theorems/c2cdd66a-2fbb-543b-99ad-547b7d41ffa2
-- title:
--   uniformWindowJumpConvergenceV1
-- statement:
--   Uniform convergence on a finite horizon implies convergence of the jumps at every positive time in that horizon when left limits exist.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
open Filter Set Topology
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch04.uniformWindowJumpConvergenceV1 (U : ℕ → NNReal → ℝ) (f : NNReal → ℝ) (T t : NNReal)
    (ht : 0 < t) (htT : t ≤ T) (l : ℕ → ℝ) (v : ℝ)
    (hU : ∀ n, Tendsto (U n) (nhdsWithin t (Iio t)) (nhds (l n)))
    (hf : Tendsto f (nhdsWithin t (Iio t)) (nhds v))
    (hu : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ s ≤ T, |U n s - f s| < δ) :
    Tendsto (fun n => U n t - l n) atTop (nhds (f t - v)) := by
  sorry
