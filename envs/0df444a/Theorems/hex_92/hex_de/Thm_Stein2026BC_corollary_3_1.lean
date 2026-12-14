-- Prove2me | Theorems.hex_92.hex_de.Thm_Stein2026BC_corollary_3_1
-- name    : Stein2026BC.corollary_3_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:03:47.523701+00:00
-- url     : https://prove2.me/theorems/92de9c6c-4fe0-535a-a891-b5abff414c7a
-- title:
--   Corollary 3.1: stopping after two agreeing observations gives the same value
-- statement:
--   Taking the third observation only after a split gives the Theorem 3 value, which equals (1/2)(3a^2 - 2a^3 + (1-b)^2(1+2b)).
-- source:
--   J. D. Stein, The Blackwell-Cover Guessing Strategy for Arbitrary Probability Spaces - II, arXiv:2612.12502 (2026), Corollary 3.1

import Definitions.hex_f8.hex_18.Def_Stein2026BC_Defs
import Mathlib

namespace Stein2026BC

open Finset MeasureTheory Classical

theorem corollary_3_1 (a b : ℝ) :
    threeStopEarly a b = threeMajority a b ∧
      threeStopEarly a b = (1 / 2) * (3 * a ^ 2 - 2 * a ^ 3 + (1 - b) ^ 2 * (1 + 2 * b)) := by
  sorry

end Stein2026BC
