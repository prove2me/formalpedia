-- Prove2me | Theorems.hex_a1.hex_14.Thm_ElliottHalberstam_sum_divisors_pow_sub_pow_le
-- name    : ElliottHalberstam.sum_divisors_pow_sub_pow_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:29:59.102851+00:00
-- url     : https://prove2.me/theorems/a114d793-4f2f-5a74-a086-2d33a1f9f092
-- title:
--   For k ≥ 3: Σ_{m, m′ ≤ y} d(m′^k − m^k) ≤ 2k y^{k−1} Σ_{u ≤ y} d(u)
-- statement:
--   For $k \ge 3$ and every natural number $y$,
--   $$\sum_{1 \le m, m' \le y} d\big(m'^k \dot- m^k\big) \le 2k\, y^{k-1} \sum_{u=1}^{y} d(u),$$
--   where $d$ is the divisor function and $\dot-$ is truncated subtraction.
--
--   _Role:_ the pair sum for higher powers in the count of proper prime powers in residue classes.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PowerClasses.lean#L146-L214

import Mathlib

open Finset

theorem ElliottHalberstam.sum_divisors_pow_sub_pow_le {k : ℕ} (hk : 3 ≤ k) (y : ℕ) :
    ∑ p ∈ Icc 1 y ×ˢ Icc 1 y, #(p.2 ^ k - p.1 ^ k).divisors ≤
      2 * k * y ^ (k - 1) * ∑ u ∈ Icc 1 y, #u.divisors := by sorry
