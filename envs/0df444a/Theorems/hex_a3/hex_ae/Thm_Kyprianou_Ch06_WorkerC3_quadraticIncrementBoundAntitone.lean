-- Prove2me | Theorems.hex_a3.hex_ae.Thm_Kyprianou_Ch06_WorkerC3_quadraticIncrementBoundAntitone
-- name    : Kyprianou.Ch06.WorkerC3.quadraticIncrementBoundAntitone
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:59:06.884872+00:00
-- url     : https://prove2.me/theorems/a3ae4295-d81c-5531-8c9e-3c8b91a41b39
-- title:
--   Quadratic increment bound forces antitonicity on nonnegative times
-- statement:
--   A real function whose increases on every nonnegative interval are at most a fixed constant times the square of the interval length is nonincreasing on nonnegative times.
-- source:
--   Kyprianou (2006), Theorem 6.7 uniqueness: deterministic fine-mesh second-moment argument.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open Filter
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.quadraticIncrementBoundAntitone (f : ℝ → ℝ) (K : ℝ)
    (h : ∀ a b : ℝ, 0 ≤ a → a ≤ b → f b ≤ f a + K * (b-a)^2) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → f b ≤ f a := by
  sorry
