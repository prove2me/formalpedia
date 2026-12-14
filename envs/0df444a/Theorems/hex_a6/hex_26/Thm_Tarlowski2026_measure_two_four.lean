-- Prove2me | Theorems.hex_a6.hex_26.Thm_Tarlowski2026_measure_two_four
-- name    : Tarlowski2026.measure_two_four
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:17:05.855006+00:00
-- url     : https://prove2.me/theorems/a626f0cc-cba9-5096-b0ff-1fa3d3d8fd9b
-- title:
--   mu_2 in base 4: 1/2 at 2, and 3/8 4^(-j) at -1-3j
-- statement:
--   In base four mu_2 puts mass 1/2 at 2 and mass (3/8) 4^(-j) at -1-3j for every j >= 0.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Proof of Theorem 4.1

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem measure_two_four (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 4 H) :
    H 2 2 - H 2 3 = 1 / 2 ∧
      ∀ j : ℕ, H 2 (-1 - 3 * j) - H 2 (-1 - 3 * j + 1) = 3 / 8 * (1 / 4) ^ j := by
  sorry

end Tarlowski2026
