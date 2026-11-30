-- Prove2me | Theorems.hex_5e.hex_d4.Thm_V7_Stage6StrictDeterministic_hardValue_linear_lower
-- name    : V7.Stage6StrictDeterministic.hardValue_linear_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:32:48.024871+00:00
-- url     : https://prove2.me/theorems/5ed43ed7-86ae-5984-b8f4-b18c18d7a382
-- title:
--   Stage6 Strict Deterministic: hard Value linear lower
-- statement:
--   A global linear lower bound exposing both affine tails.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L357-L381
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L357-L381

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.hardValue_linear_lower {eps H : ℝ} (heps : 0 < eps) (hH : 0 < H)
    (z : ℝ) :
    (2 * eps) * |z| - 4 * (2 * eps) * H ≤ hardValue eps H z := by sorry
