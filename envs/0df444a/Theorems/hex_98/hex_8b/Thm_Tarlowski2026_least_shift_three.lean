-- Prove2me | Theorems.hex_98.hex_8b.Thm_Tarlowski2026_least_shift_three
-- name    : Tarlowski2026.least_shift_three
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:15:38.693606+00:00
-- url     : https://prove2.me/theorems/988bd018-18af-5316-ad4c-a41be8aee147
-- title:
--   Theorem 4.1, base 3: T_le(3) = T_lt(3) = 23
-- statement:
--   In base three the least t >= 1 with c_t <= 1/2 and the least with c_t < 1/2 are both 23.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Theorem 4.1

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem least_shift_three (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 3 H) :
    IsLeast {t : ℕ | 1 ≤ t ∧ H t 0 ≤ 1 / 2} 23 ∧ IsLeast {t : ℕ | 1 ≤ t ∧ H t 0 < 1 / 2} 23 := by
  sorry

end Tarlowski2026
