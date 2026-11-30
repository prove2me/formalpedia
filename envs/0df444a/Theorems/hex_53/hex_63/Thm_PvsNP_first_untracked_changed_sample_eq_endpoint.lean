-- Prove2me | Theorems.hex_53.hex_63.Thm_PvsNP_first_untracked_changed_sample_eq_endpoint
-- name    : PvsNP.first_untracked_changed_sample_eq_endpoint
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T02:06:20.62655+00:00
-- url     : https://prove2.me/theorems/5363086e-2f4a-51fa-9321-4a41b5adc8f7
-- title:
--   Two tape endpoints detect the first untracked changed sample
-- statement:
--   For a unit-motion work head, record the endpoints of the interval containing no previously untracked changed symbols. While every earlier sampled symbol outside a watched set equals its initial value, the next sampled symbol is both untracked and changed exactly when the head hits one of the tracked endpoints.
-- source:
--   Exact two-endpoint tape monitor for effective work reads.

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Function.Basic
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

theorem PvsNP.first_untracked_changed_sample_eq_endpoint {Symbol : Type} [DecidableEq Symbol]
    (baseline : ℤ → Symbol) (tracked : Finset ℤ)
    (head : ℕ → ℤ) (write : ℕ → Symbol) (tape : ℕ → ℤ → Symbol)
    (horizon : ℕ) (leftSentinel rightSentinel : ℤ) (bounds : ℕ → ℤ × ℤ)
    (initial : tape 0 = baseline) (initialBounds : bounds 0 = (leftSentinel, rightSentinel))
    (advance : ∀ j < horizon, head j - 1 ≤ head (j + 1) ∧ head (j + 1) ≤ head j + 1)
    (changes : ∀ j < horizon, tape (j + 1) = Function.update (tape j) (head j) (write j))
    (reached : ∀ j ≤ horizon, leftSentinel < head j ∧ head j < rightSentinel)
    (valid : ∀ j < horizon, head j ∈ tracked ∨ tape j (head j) = baseline (head j))
    (update : ∀ j < horizon, bounds (j + 1) =
      (if (head j ∉ tracked ∧ write j ≠ baseline (head j)) ∧ head j < head (j + 1)
          then head j else (bounds j).1,
       if (head j ∉ tracked ∧ write j ≠ baseline (head j)) ∧ head (j + 1) ≤ head j
          then head j else (bounds j).2)) :
    (head horizon ∉ tracked ∧ tape horizon (head horizon) ≠ baseline (head horizon)) ↔
      head horizon = (bounds horizon).1 ∨ head horizon = (bounds horizon).2 := by sorry
