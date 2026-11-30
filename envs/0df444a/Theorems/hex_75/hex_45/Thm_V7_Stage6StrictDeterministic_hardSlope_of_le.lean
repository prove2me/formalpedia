-- Prove2me | Theorems.hex_75.hex_45.Thm_V7_Stage6StrictDeterministic_hardSlope_of_le
-- name    : V7.Stage6StrictDeterministic.hardSlope_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:19:51.796614+00:00
-- url     : https://prove2.me/theorems/75454050-f39e-5720-a248-c000cf2dff99
-- title:
--   Stage6 Strict Deterministic: hard Slope of le
-- statement:
--   The Stage6 Strict Deterministic construction uses the hard Slope of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L29-L30
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L29-L30

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.hardSlope_of_le {eps H z : ℝ} (hz : z ≤ H) :
    hardSlope eps H z = -(2 * eps) := by sorry
