-- Prove2me | Theorems.hex_c7.hex_58.Thm_PvsNP_CommutingModeDefectLedger_injections_from_mode_counts
-- name    : PvsNP.CommutingModeDefectLedger.injections_from_mode_counts
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T10:32:27.941882+00:00
-- url     : https://prove2.me/theorems/c7583e78-6126-590f-966f-e819ebf590a8
-- title:
--   A commuting additive mode schedule propagates each injection by its future mode counts
-- statement:
--   Consider an additive commutative monoid and a family of additive actions indexed by one natural multiplicity for each mode. The all-zero multiplicity acts as the identity, and adding two multiplicity vectors acts as applying the first and then the second. At each step, choose a single mode, apply its one-use action to the current value and add an externally supplied source. The source at time zero is the initial value. Let the cumulative count for each mode increase on each use. Prove that at time t the value is the sum of the contributions from source times zero through t. The action on the contribution from time s is indexed by the componentwise difference between the cumulative counts at t and s.
-- source:
--   Duhamel expansion for additive mode changes, specialized to count actions of commuting convolution operators.

import Mathlib

set_option autoImplicit false

theorem PvsNP.CommutingModeDefectLedger.injections_from_mode_counts {M V : Type} [DecidableEq M] [AddCommMonoid V]
    (action : (M → ℕ) → V →+ V)
    (zero_action : ∀ value, action 0 value = value)
    (add_action : ∀ first second value,
      action (first+second) value = action second (action first value))
    (mode : ℕ → M) (counts : ℕ → M → ℕ) (source value : ℕ → V)
    (initialCounts : counts 0 = 0)
    (countStep : ∀ j, counts (j+1) = counts j + (fun i => if i = mode j then 1 else 0))
    (initialValue : value 0 = source 0)
    (valueStep : ∀ j, value (j+1) =
      action (fun i => if i = mode j then 1 else 0) (value j) + source (j+1))
    (t : ℕ) :
    value t = ∑ s ∈ Finset.range (t+1), action (counts t - counts s) (source s) := by sorry
