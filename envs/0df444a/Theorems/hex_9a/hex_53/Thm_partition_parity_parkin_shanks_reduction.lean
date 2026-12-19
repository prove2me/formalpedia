-- Prove2me | Theorems.hex_9a.hex_53.Thm_partition_parity_parkin_shanks_reduction
-- name    : partition_parity_parkin_shanks_reduction
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T04:53:56.936332+00:00
-- url     : https://prove2.me/theorems/9a53012f-88a8-5ce0-915b-6c5bda27efd6
-- title:
--   Pentagonal recurrence reduction for Parkin-Shanks partition parity
-- statement:
--   Reduces the 1/2 natural density of even and odd partition numbers to the mod-2 pentagonal recurrence and the density-1/2 hypothesis for the generated sequence.

import Mathlib

open Filter
open scoped Classical Topology

theorem partition_parity_parkin_shanks_reduction
    (hp : ∀ n : ℕ, 0 < n → (Fintype.card (Nat.Partition n) : ZMod 2) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        if n - 2 * k ∈ Set.range pentagonal then (Fintype.card (Nat.Partition k) : ZMod 2) else 0)
    (h2 : ∃ a : ℕ → ZMod 2, a 0 = 1 ∧
      (∀ n : ℕ, 0 < n → a n =
        ∑ k ∈ Finset.range (n / 2 + 1),
          if n - 2 * k ∈ Set.range pentagonal then a k else 0) ∧
      Tendsto (fun b : ℕ => (({n : ℕ | a n = 1} ∩ Set.Iio b).ncard : ℝ) / ((Set.Iio b).ncard : ℝ))
        atTop (𝓝 (1 / 2))) :
    Tendsto (fun b : ℕ => (({n : ℕ | Even (Fintype.card (Nat.Partition n))} ∩ Set.Iio b).ncard : ℝ) / ((Set.Iio b).ncard : ℝ))
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun b : ℕ => (({n : ℕ | Odd (Fintype.card (Nat.Partition n))} ∩ Set.Iio b).ncard : ℝ) / ((Set.Iio b).ncard : ℝ))
      atTop (𝓝 (1 / 2)) := by sorry
