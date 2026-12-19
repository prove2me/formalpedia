-- Prove2me | Theorems.hex_91.hex_25.Thm_erdos825_esymm_step
-- name    : erdos825_esymm_step
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T03:46:05.577393+00:00
-- url     : https://prove2.me/theorems/9125636b-747f-59b5-9f22-f2e28b00cc75
-- title:
--   Elementary symmetric sum step inequality
-- statement:
--   For a finite set s and nonnegative real weights r on s, and any integer k >= 1, k times the degree-k elementary symmetric sum is at most the degree-(k-1) elementary symmetric sum times the sum of all weights.

import Mathlib

open Finset BigOperators

theorem erdos825_esymm_step {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * ∑ A ∈ s.powersetCard k, ∏ i ∈ A, r i ≤
      (∑ B ∈ s.powersetCard (k - 1), ∏ i ∈ B, r i) * ∑ i ∈ s, r i := by sorry
