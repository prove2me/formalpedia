-- Prove2me | Theorems.hex_ba.hex_b7.Thm_Tarlowski2026_least_shift_four
-- name    : Tarlowski2026.least_shift_four
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:15:52.148137+00:00
-- url     : https://prove2.me/theorems/bab741b1-93e7-5fa2-9084-22a7c8780296
-- title:
--   Theorem 4.1, base 4: T_le(4) = 2 and T_lt(4) = 11
-- statement:
--   In base four the least t >= 1 with c_t <= 1/2 is 2 (c_2 = 1/2) and the least with c_t < 1/2 is 11.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Theorem 4.1

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem least_shift_four (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 4 H) :
    IsLeast {t : ℕ | 1 ≤ t ∧ H t 0 ≤ 1 / 2} 2 ∧ IsLeast {t : ℕ | 1 ≤ t ∧ H t 0 < 1 / 2} 11 := by
  sorry

end Tarlowski2026
