-- Prove2me | Theorems.hex_b9.hex_3e.Thm_ElliottHalberstam_sum_divisors_sq_sub_sq_le
-- name    : ElliottHalberstam.sum_divisors_sq_sub_sq_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:29:47.726072+00:00
-- url     : https://prove2.me/theorems/b93ee971-c71b-538d-8f99-668addf66bc1
-- title:
--   Σ_{m, m′ ≤ y} d(m′² − m²) ≤ (Σ_{u ≤ 2y} d(u))²
-- statement:
--   For every natural number $y$,
--   $$\sum_{1 \le m, m' \le y} d\big(m'^2 \dot- m^2\big) \le \Big(\sum_{u=1}^{2y} d(u)\Big)^2,$$
--   where $d$ is the divisor function and $\dot-$ is truncated subtraction (so only $m < m'$ contribute).
--
--   _Role:_ the pair sum for squares in the count of proper prime powers in residue classes.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PowerClasses.lean#L112-L144

import Mathlib

open Finset

theorem ElliottHalberstam.sum_divisors_sq_sub_sq_le (y : ℕ) :
    ∑ p ∈ Icc 1 y ×ˢ Icc 1 y, #(p.2 ^ 2 - p.1 ^ 2).divisors ≤
      (∑ u ∈ Icc 1 (2 * y), #u.divisors) ^ 2 := by sorry
