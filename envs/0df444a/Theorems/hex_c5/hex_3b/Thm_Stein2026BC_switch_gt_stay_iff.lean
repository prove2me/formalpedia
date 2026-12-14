-- Prove2me | Theorems.hex_c5.hex_3b.Thm_Stein2026BC_switch_gt_stay_iff
-- name    : Stein2026BC.switch_gt_stay_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:03:09.171033+00:00
-- url     : https://prove2.me/theorems/c53b1516-33d2-533b-af2d-505478aec205
-- title:
--   Section II: Switch on Failure beats Stay on Success exactly when a + b > 1
-- statement:
--   For a > b, two-observation Switch on Failure has strictly larger success probability than Stay on Success if and only if a + b > 1.
-- source:
--   J. D. Stein, The Blackwell-Cover Guessing Strategy for Arbitrary Probability Spaces - II, arXiv:2612.12502 (2026), Section II, remark after Theorem 2

import Definitions.hex_f8.hex_18.Def_Stein2026BC_Defs
import Mathlib

namespace Stein2026BC

open Finset MeasureTheory Classical

theorem switch_gt_stay_iff (a b : ℝ) (hab : b < a) :
    stay a b (1 / 2) < switch a b (1 / 2) ↔ 1 < a + b := by
  sorry

end Stein2026BC
