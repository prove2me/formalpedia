-- Prove2me | Theorems.hex_4d.hex_b0.Thm_erdos825_swap_prod
-- name    : erdos825_swap_prod
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T03:46:03.927939+00:00
-- url     : https://prove2.me/theorems/4db04be3-d0a4-53d6-bdec-4f3fccbc5a1c
-- title:
--   Product swap ratio bound inside [X, 2X)
-- statement:
--   If every element of a finite set S of natural numbers lies in [X, 2X) with X > 0, and s in S is replaced by s' not in S with X <= s' < s, then the product strictly decreases and the original product is strictly less than twice the new product.

import Mathlib

open Finset BigOperators

theorem erdos825_swap_prod (S : Finset ℕ) (X s s' : ℕ) (hX : 0 < X)
    (hS : ∀ x ∈ S, X ≤ x ∧ x < 2 * X)
    (hs : s ∈ S) (hs'S : s' ∉ S) (hs'X : X ≤ s') (hlt : s' < s) :
    ∏ x ∈ insert s' (S.erase s), x < ∏ x ∈ S, x ∧
      ∏ x ∈ S, x < 2 * ∏ x ∈ insert s' (S.erase s), x := by sorry
