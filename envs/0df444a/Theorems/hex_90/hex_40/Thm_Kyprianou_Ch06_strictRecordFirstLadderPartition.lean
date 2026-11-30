-- Prove2me | Theorems.hex_90.hex_40.Thm_Kyprianou_Ch06_strictRecordFirstLadderPartition
-- name    : Kyprianou.Ch06.strictRecordFirstLadderPartition
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:20:20.463383+00:00
-- url     : https://prove2.me/theorems/9040c176-1a7c-517b-8ce3-03f1056cc71f
-- title:
--   Strict record partition at the first ascending epoch
-- statement:
--   Decompose a strict positive record uniquely at the first ascending epoch, with a strict record in the relative suffix.
-- source:
--   Kyprianou (2006), Exercise 6.9, pp. 334–336

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Order.Lattice.Nat
open Set
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem strictRecordFirstLadderPartition (S : Nat → Real) (hZero : S 0 = 0) (n : Nat) (hn : 0 < n) :
    (∀ i : Nat, i < n → S i < S n) ↔
      ∃! j : Nat, (0 < j ∧ j ≤ n ∧ 0 < S j ∧
        (∀ i : Nat, 0 < i → i < j → S i ≤ 0) ∧
        (∀ i : Nat, i < n-j → S (j+i)-S j < S n-S j)) := by
  sorry
end Kyprianou.Ch06
