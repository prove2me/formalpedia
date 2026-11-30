-- Prove2me | Theorems.hex_bf.hex_09.Thm_Kyprianou_Ch06_firstStrictLadderEpochCriterion
-- name    : Kyprianou.Ch06.firstStrictLadderEpochCriterion
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:20:21.390357+00:00
-- url     : https://prove2.me/theorems/bf09c6aa-a873-5829-a811-dbc3b35b75d0
-- title:
--   First strict ascending ladder epoch and no-hit criterion
-- statement:
--   Characterise the extended-natural first strict ascending epoch by its positive value and the nonpositive previous values; characterise survival by a finite horizon.
-- source:
--   Kyprianou (2006), Exercise 6.9, pp. 334–336

import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
open Set
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem firstStrictLadderEpochCriterion (S : Nat → Real) :
    let N : WithTop Nat := sInf ((fun n : Nat => (n : WithTop Nat)) ''
      {n : Nat | 0 < n ∧ 0 < S n})
    (∀ k : Nat, N = (k : WithTop Nat) ↔
      0 < k ∧ 0 < S k ∧ ∀ j : Nat, 0 < j → j < k → S j ≤ 0) ∧
    (∀ k : Nat, (k : WithTop Nat) < N ↔
      ∀ j : Nat, 0 < j → j ≤ k → S j ≤ 0) := by
  sorry
end Kyprianou.Ch06
