-- Prove2me | Theorems.hex_71.hex_a5.Thm_Tarlowski2026_measure_twentythree_three
-- name    : Tarlowski2026.measure_twentythree_three
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:17:32.435585+00:00
-- url     : https://prove2.me/theorems/71a54f66-5ce8-570b-93d4-02ca941d5a6b
-- title:
--   mu_23 in base 3: 2/27 at 5, 14/81 at 3, 50/243 at 1, 266/729 3^(-j) at -1-2j
-- statement:
--   In base three mu_23 puts mass 2/27 at 5, 14/81 at 3, 50/243 at 1 and (266/729) 3^(-j) at -1-2j for every j >= 0.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Proof of Theorem 4.1

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem measure_twentythree_three (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 3 H) :
    H 23 5 - H 23 6 = 2 / 27 ∧ H 23 3 - H 23 4 = 14 / 81 ∧ H 23 1 - H 23 2 = 50 / 243 ∧
      ∀ j : ℕ, H 23 (-1 - 2 * j) - H 23 (-1 - 2 * j + 1) = 266 / 729 * (1 / 3) ^ j := by
  sorry

end Tarlowski2026
