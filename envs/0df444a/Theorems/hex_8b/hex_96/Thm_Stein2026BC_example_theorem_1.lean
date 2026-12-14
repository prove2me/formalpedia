-- Prove2me | Theorems.hex_8b.hex_96.Thm_Stein2026BC_example_theorem_1
-- name    : Stein2026BC.example_theorem_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:02:21.766233+00:00
-- url     : https://prove2.me/theorems/8b969361-47c9-5adb-a309-695556da1e1e
-- title:
--   Example after Theorem 1: probabilities 0.8, 0.4, 0.2 give success 0.5
-- statement:
--   With set probabilities 0.8, 0.4, 0.2 the single-observation strategy names the first set with probability 0.5.
-- source:
--   J. D. Stein, The Blackwell-Cover Guessing Strategy for Arbitrary Probability Spaces - II, arXiv:2612.12502 (2026), Section I, example after Theorem 1

import Definitions.hex_f8.hex_18.Def_Stein2026BC_Defs
import Mathlib

namespace Stein2026BC

open Finset MeasureTheory Classical

theorem example_theorem_1 : bcN ![(0.8 : ℝ), 0.4, 0.2] 0 = 0.5 := by
  sorry

end Stein2026BC
