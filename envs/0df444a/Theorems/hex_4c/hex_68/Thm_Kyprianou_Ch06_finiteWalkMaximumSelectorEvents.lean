-- Prove2me | Theorems.hex_4c.hex_68.Thm_Kyprianou_Ch06_finiteWalkMaximumSelectorEvents
-- name    : Kyprianou.Ch06.finiteWalkMaximumSelectorEvents
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:18:13.710246+00:00
-- url     : https://prove2.me/theorems/4c68b8be-6fa0-5815-bf58-e5bdd3c009a0
-- title:
--   Finite walk maximum selector events
-- statement:
--   First and last finite maximum indices are characterised by complementary strict and weak inequalities.
-- source:
--   Kyprianou (2006), Exercise 6.9(ii), solution p. 335

import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Lattice.Nat
open Set
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem finiteWalkMaximumSelectorEvents (S : Nat → Real) (k l : Nat) :
    let high := sSup (S '' {n : Nat | n ≤ k+l})
    let I := {n : Nat | n ≤ k+l ∧ S n = high}
    (sInf I = k ↔
      (∀ j : Nat, j < k → S j < S k) ∧
      (∀ j : Nat, 0 < j → j ≤ l → S (k+j) - S k ≤ 0)) ∧
    (sSup I = k ↔
      (∀ j : Nat, j < k → S j ≤ S k) ∧
      (∀ j : Nat, 0 < j → j ≤ l → S (k+j) - S k < 0)) := by
  sorry
end Kyprianou.Ch06
