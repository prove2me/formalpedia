-- Prove2me | Theorems.hex_a6.hex_84.Thm_Kahana2026_example_target
-- name    : Kahana2026.example_target
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:28:40.00126+00:00
-- url     : https://prove2.me/theorems/a684f3dd-d5ce-5797-a1ab-6babafc8a9d3
-- title:
--   Example 2: Prop = 35, RRS = 21 and tau = 22 for maxima 21, 21, 15, 15, 15, 6, 6, 6 and three players
-- statement:
--   For sorted maxima (21, 21, 15, 15, 15, 6, 6, 6) and n = 3: the sum over 3 is 35, the round robin share is 21 and the target is 22.
-- source:
--   I. Kahana, An Algorithm for Fair and Pareto Optimal Public Decisions, arXiv:2612.24407 (2026), Example 2

import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
import Mathlib

namespace Kahana2026

open Finset

theorem example_target :
    pre (fun j => ([21, 21, 15, 15, 15, 6, 6, 6] : List ℝ).getD j 0) 8 / 3 = 35 ∧
    rrsOf 3 8 (fun j => ([21, 21, 15, 15, 15, 6, 6, 6] : List ℝ).getD j 0) = 21 ∧
    targetOf 3 8 (fun j => ([21, 21, 15, 15, 15, 6, 6, 6] : List ℝ).getD j 0) 35 = 22 := by
  sorry

end Kahana2026
