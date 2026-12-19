-- Prove2me | Theorems.hex_55.hex_23.Thm_erdos51_totient_deletion_reduction
-- name    : erdos51_totient_deletion_reduction
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T04:33:53.610455+00:00
-- url     : https://prove2.me/theorems/55236db4-1ea6-543a-a295-62dbeefcbe7c
-- title:
--   Prime-deletion reduction for Erdos 51
-- statement:
--   Reduces Erdos 51 (arbitrarily large ratio n(a)/a for least totient preimages) to a residual ratio test and finite deletion-minimal support test.

import Mathlib

open Filter
open scoped Nat

theorem erdos51_totient_deletion_reduction
    (h1 : ∀ (K c : ℕ) (S : Finset ℕ), 0 < c → c.primeFactors ⊆ S →
      K * φ c ≤ c → K * (∏ p ∈ S, (p - 1)) ≤ ∏ p ∈ S, p)
    (h2 : ∀ K : ℕ, ∃ n : ℕ, K < φ n ∧
      ∀ c ∈ (φ n).divisors, c < K * φ c →
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p - 1 ∣ φ n) →
        c.primeFactors ⊆ S → c * (∏ p ∈ S, (p - 1)) = φ n →
        (∀ p ∈ S, ¬ (c * (p - 1)).primeFactors ⊆ S.erase p) →
        K * (∏ p ∈ S, (p - 1)) ≤ ∏ p ∈ S, p) :
    ∃ A : Set ℕ, ∃ n : A → ℕ,
      A.Infinite ∧
      (∀ a : A, IsLeast (Nat.totient ⁻¹' {(a : ℕ)}) (n a)) ∧
      Tendsto (fun a : A => (n a : ℝ) / (a : ℝ)) atTop atTop := by sorry
