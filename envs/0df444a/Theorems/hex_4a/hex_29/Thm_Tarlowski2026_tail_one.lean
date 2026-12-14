-- Prove2me | Theorems.hex_4a.hex_29.Thm_Tarlowski2026_tail_one
-- name    : Tarlowski2026.tail_one
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:13:19.734609+00:00
-- url     : https://prove2.me/theorems/4a290a32-4289-5f1e-b723-9c843c6c2735
-- title:
--   Equation (2.4): H_1(x) = 1 - b^(-1-floor((1-x)/(b-1))) for x <= 1, and 0 for x > 1
-- statement:
--   The tail of mu_1 has the closed form 1 - b^(-1 - floor((1-x)/(b-1))) for x <= 1 and is 0 for x > 1.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Equation (2.4)

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem tail_one (b : ℕ) (hb : 2 ≤ b) (x : ℤ) :
    tail1 b x = if x ≤ 1 then 1 - (b : ℝ) ^ (-1 - (1 - x) / ((b : ℤ) - 1)) else 0 := by
  sorry

end Tarlowski2026
