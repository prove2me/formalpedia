-- Prove2me | Theorems.hex_5f.hex_8a.Thm_Tarlowski2026_base_four
-- name    : Tarlowski2026.base_four
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:14:59.742797+00:00
-- url     : https://prove2.me/theorems/5f8a403b-d9d6-5eeb-ac68-a79cea05189c
-- title:
--   Base 4: H_2(-3) = 7/8, H_3(1) = 1/4, c_11 = 13/32 < 1/2
-- statement:
--   In base four, H_2(-3) = 7/8, H_3(1) = 1/4 and mu_11(N) = 13/32 < 1/2.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Equation (3.1)

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem base_four (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 4 H) :
    H 2 (-3) = 7 / 8 ∧ H 3 1 = 1 / 4 ∧ H 11 0 = 13 / 32 ∧ H 11 0 < 1 / 2 := by
  sorry

end Tarlowski2026
