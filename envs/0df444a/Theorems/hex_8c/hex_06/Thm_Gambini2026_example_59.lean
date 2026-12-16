-- Prove2me | Theorems.hex_8c.hex_06.Thm_Gambini2026_example_59
-- name    : Gambini2026.example_59
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T02:28:14.039512+00:00
-- url     : https://prove2.me/theorems/8c06a2aa-2fdf-59e6-acb2-e6b7f3839946
-- title:
--   Section 4.1: v_59(s(118, 74)) = 3 with v_59(B_44) = 1
-- statement:
--   v_59(s(118, 74)) = 3 and v_59(B_44) = 1; the index conditions hold for (59, 2, 1, 44) and the formula fails.
-- source:
--   A. Gambini, Counterexamples to valuation formulas for Stirling numbers of the first kind, arXiv:2612.21939 (2026), Section 4.1

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib

namespace Gambini2026

theorem example_59 :
    padicValNat 59 (Nat.stirlingFirst 118 74) = 3 ∧ padicValRat 59 (bernoulli 44) = 1 ∧
      HQAdmissible 59 2 1 44 ∧ ¬ HQPredicts 59 2 1 44 := by
  sorry

end Gambini2026
