-- Prove2me | Theorems.hex_5c.hex_0c.Thm_PvsNP_interval_union_support_count
-- name    : PvsNP.interval_union_support_count
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T22:01:26.887081+00:00
-- url     : https://prove2.me/theorems/5c0ce8bb-0d9a-5640-b5fa-a6e4cc64c028
-- title:
--   Counting supports consisting of at most a fixed number of intervals
-- statement:
--   On a line of a fixed finite length, the number of supports that are unions of at most r half-open intervals is at most (1+(length+1)^2)^r.
-- source:
--   Original interval-budget argument for iterated one-head replay.

import Mathlib.SetTheory.Cardinal.NatCard

set_option autoImplicit false

theorem PvsNP.interval_union_support_count (positions slots : ℕ) :
    Nat.card {support : Finset (Fin positions) //
      ∃ endpoints : Fin slots → Option (Fin (positions + 1) × Fin (positions + 1)),
        ∀ i : Fin positions, i ∈ support ↔
          ∃ j a b, endpoints j = some (a, b) ∧ a.val ≤ i.val ∧ i.val < b.val} ≤
      (1 + (positions + 1) ^ 2) ^ slots := by sorry
