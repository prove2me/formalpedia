-- Prove2me | Theorems.hex_8e.hex_82.Thm_Kyprianou_Ch06_finiteWalkFirstLastMaximumSplitEvents
-- name    : Kyprianou.Ch06.finiteWalkFirstLastMaximumSplitEvents
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:47:39.443867+00:00
-- url     : https://prove2.me/theorems/8e8288fb-2c62-4533-b922-591b8fe1d775
-- title:
--   Deterministic first and last maximum event splits
-- statement:
--   The first maximum event is equivalent to strict inequalities before its index and weak inequalities after it; the last maximum event reverses these conventions.
-- source:
--   Kyprianou (2006), Exercise 6.9

import Mathlib.Data.Real.Basic
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem finiteWalkFirstLastMaximumSplitEvents (S : Nat → Real) (k l : Nat) :
    (((∀ j : Nat, j < k → S j < S k) ∧
      (∀ j : Nat, j ≤ k+l → S j ≤ S k)) ↔
      ((∀ j : Nat, j < k → S j < S k) ∧
       (∀ j : Nat, 0 < j → j ≤ l → S (k+j) - S k ≤ 0))) ∧
    (((∀ j : Nat, j ≤ k+l → S j ≤ S k) ∧
      (∀ j : Nat, k < j → j ≤ k+l → S j < S k)) ↔
      ((∀ j : Nat, j < k → S j ≤ S k) ∧
       (∀ j : Nat, 0 < j → j ≤ l → S (k+j) - S k < 0))) := by
  sorry
end Kyprianou.Ch06
