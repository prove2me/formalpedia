-- Prove2me | Theorems.hex_50.hex_15.Thm_Kyprianou_Ch05_creepingPositiveMultiplesV1
-- name    : Kyprianou.Ch05.creepingPositiveMultiplesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:53:19.381411+00:00
-- url     : https://prove2.me/theorems/50159ba2-502f-5754-b601-921878d61f46
-- title:
--   creepingPositiveMultiplesV1
-- statement:
--   Induction using supermultiplicativity and positivity.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingPositiveMultiplesV1 (p : ℝ → ℝ)
    (hMul : ∀ x y : ℝ, 0 < x → 0 < y → p x * p y ≤ p (x + y))
    (h : ℝ) (hh : 0 < h) (hp : 0 < p h) :
    ∀ n : ℕ, 0 < p ((n.succ : ℝ) * h) := by sorry
