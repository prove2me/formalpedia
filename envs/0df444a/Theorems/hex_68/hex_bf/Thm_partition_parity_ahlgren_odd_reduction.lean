-- Prove2me | Theorems.hex_68.hex_bf.Thm_partition_parity_ahlgren_odd_reduction
-- name    : partition_parity_ahlgren_odd_reduction
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T04:33:53.809695+00:00
-- url     : https://prove2.me/theorems/68bf2e72-1d83-5c12-8ba8-41147753e31e
-- title:
--   Integral-weight reciprocal eta-power reduction for Ahlgren odd partitions
-- statement:
--   Reduces Ahlgren's lower bound on odd partition counts in arithmetic progressions to inverse Euler product parity, Radu nonvanishing, modularity, and a mod-2 coefficient estimate.

import Mathlib

open Real Filter Asymptotics

theorem partition_parity_ahlgren_odd_reduction
    (h1 : ∃ b : ℕ → ℤ,
      PowerSeries.mk b * (PowerSeries.expand 3 (by decide)
        (PowerSeries.pentagonalSeries ℤ)) ^ 8 = 1 ∧
      ∀ m : ℕ, Odd (b m) ↔ 24 ∣ m ∧ Odd (Fintype.card (Nat.Partition (m / 24))))
    (seed : ∀ s u : ℕ, 0 < s → s < u → ∃ n : ℕ, n ≡ s [MOD u] ∧ Odd (Fintype.card (Nat.Partition n)))
    (modular : ∀ b : ℕ → ℤ,
      PowerSeries.mk b * (PowerSeries.expand 3 (by decide)
        (PowerSeries.pentagonalSeries ℤ)) ^ 8 = 1 →
      ∀ s u : ℕ, 0 < s → s < u →
      ∃ (L k : ℕ) (F : ModularForm
          (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) (12 * (k : ℤ) - 4)),
        0 < L ∧ UpperHalfPlane.qExpansion 1 F =
          UpperHalfPlane.qExpansion 1 ModularForm.discriminant ^ k *
            PowerSeries.mk (fun j : ℕ =>
              if j + 1 ≡ 24 * s [MOD 24 * u] then (b (j + 1) : ℂ) else 0))
    (count : ∀ (L k : ℕ) (F : ModularForm
        (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) (12 * (k : ℤ) - 4))
        (a : ℕ → ℤ), 0 < L →
      UpperHalfPlane.qExpansion 1 F =
        UpperHalfPlane.qExpansion 1 ModularForm.discriminant ^ k *
          PowerSeries.mk (fun j => (a j : ℂ)) →
      (∃ j : ℕ, 0 < j ∧ Odd (a j)) →
      (fun X : ℝ ↦ √X / X.log.log) =O[atTop]
        fun X : ℝ ↦ ({j : ℕ | (j : ℝ) ≤ X ∧ Odd (a j)}.ncard : ℝ)) :
    ∀ r t, 0 < t →
      (fun X : ℝ ↦ √X / X.log) =O[atTop]
        fun X : ℝ ↦ ({n : ℕ | n ≤ X ∧ n ≡ r [MOD t] ∧ Odd (Fintype.card (Nat.Partition n))}.ncard : ℝ) := by sorry
