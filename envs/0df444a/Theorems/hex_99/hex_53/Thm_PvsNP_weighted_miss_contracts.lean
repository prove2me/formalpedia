-- Prove2me | Theorems.hex_99.hex_53.Thm_PvsNP_weighted_miss_contracts
-- name    : PvsNP.weighted_miss_contracts
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T19:42:31.970674+00:00
-- url     : https://prove2.me/theorems/9953e786-ae37-4861-8c59-6d6aa10a2cf4
-- title:
--   Weighted prediction misses contract candidate mass
-- statement:
--   Suppose a finite family of candidates has nonnegative integer weights. A transition decreases every weight and at least halves the weights of a marked group which has a fifth or more of the starting mass. Then the remaining mass is at most nine tenths of the starting mass.
-- source:
--   The contraction step for the weighted one-work-tape version-space scan with sparse correction budgets.

import Mathlib

theorem PvsNP.weighted_miss_contracts {C : Type*}
    (candidates : Finset C) (before after : C → ℕ)
    (penalized : C → Prop) [DecidablePred penalized]
    (decrease : ∀ c ∈ candidates, after c ≤ before c)
    (halve : ∀ c ∈ candidates, penalized c → 2 * after c ≤ before c)
    (mass : ∑ c ∈ candidates, before c ≤
      5 * ∑ c ∈ candidates, if penalized c then before c else 0) :
    10 * (∑ c ∈ candidates, after c) ≤ 9 * (∑ c ∈ candidates, before c) := by sorry
