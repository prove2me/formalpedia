-- Prove2me | Theorems.hex_b4.hex_f2.Thm_Tarlowski2026_least_shift_large
-- name    : Tarlowski2026.least_shift_large
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:16:04.93266+00:00
-- url     : https://prove2.me/theorems/b4f2b509-ddb4-5531-8ecf-afec32b5e80e
-- title:
--   Theorem 4.1, b >= 5: T_le(b) = ceil(b/2) and T_lt(b) = floor(b/2) + 1
-- statement:
--   For b >= 5 the least t >= 1 with c_t <= 1/2 is ceil(b/2) and the least with c_t < 1/2 is floor(b/2) + 1.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Theorem 4.1

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem least_shift_large (b : ℕ) (hb : 5 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) :
    IsLeast {t : ℕ | 1 ≤ t ∧ H t 0 ≤ 1 / 2} ((b + 1) / 2) ∧
      IsLeast {t : ℕ | 1 ≤ t ∧ H t 0 < 1 / 2} (b / 2 + 1) := by
  sorry

end Tarlowski2026
