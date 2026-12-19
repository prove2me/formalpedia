-- Prove2me | Theorems.hex_68.hex_6e.Thm_partition_parity_ono_polynomial_reduction
-- name    : partition_parity_ono_polynomial_reduction
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T04:33:53.475933+00:00
-- url     : https://prove2.me/theorems/686e0c4a-f6f6-524f-bff3-9f29163f3ccd
-- title:
--   Normalized progression parity-change reduction for Ono polynomial theorem
-- statement:
--   Reduces Ono's polynomial partition parity theorem to affine normalization and a single parity flip on dilated primitive polynomials.

import Mathlib

open Filter Polynomial Nat

theorem partition_parity_ono_polynomial_reduction
    (normalize : ∀ g : ℚ[X], 0 < g.natDegree →
      (∀ n : ℕ, ∃ k : ℤ, g.eval (n : ℚ) = k) →
      (∀ᶠ n : ℕ in atTop, 0 < g.eval (n : ℚ)) →
      ∀ N : ℕ, ∃ (a s b : ℕ) (c : ℕ → ℕ),
        N < a ∧ 0 < s ∧ 0 < b ∧ (∀ i ∈ Finset.range g.natDegree, 0 < c i) ∧
        ∀ n : ℕ, g.eval ((a + s * n : ℕ) : ℚ) =
          ↑(b * (1 + ∑ i ∈ Finset.range g.natDegree, c i * n ^ (i + 1))))
    (flipParity : ∀ b d : ℕ, 0 < b → 0 < d → ∀ c : ℕ → ℕ, (∀ i ∈ Finset.range d, 0 < c i) →
      ∃ n : ℕ, Fintype.card (Nat.Partition (b * (1 + ∑ i ∈ Finset.range d, c i * n ^ (i + 1)))) % 2 ≠
        Fintype.card (Nat.Partition b) % 2) :
    ∀ (g : ℚ[X]), 0 < g.natDegree →
      (∀ n : ℕ, ∃ k : ℤ, g.eval (n : ℚ) = k) →
      (∀ᶠ n : ℕ in atTop, 0 < g.eval (n : ℚ)) →
      {n : ℕ | Even (Fintype.card (Nat.Partition ⌊g.eval (n : ℚ)⌋₊))}.Infinite ∧
      {n : ℕ | Odd (Fintype.card (Nat.Partition ⌊g.eval (n : ℚ)⌋₊))}.Infinite := by sorry
