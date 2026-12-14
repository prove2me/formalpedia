-- Prove2me | Theorems.hex_57.hex_d1.Thm_Tarlowski2026_tail_mul_base
-- name    : Tarlowski2026.tail_mul_base
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:13:54.440761+00:00
-- url     : https://prove2.me/theorems/57d1f390-6c9f-555d-9bab-429a07c8c936
-- title:
--   mu_(bt) = mu_t, at the level of tails
-- statement:
--   H_(bt)(x) = H_t(x) for every t and x (the case r_0 = 0 of the recursion).
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Section 2, after (2.3)

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem tail_mul_base (b : ℕ) (hb : 2 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H)
    (t : ℕ) (x : ℤ) : H (b * t) x = H t x := by
  sorry

end Tarlowski2026
