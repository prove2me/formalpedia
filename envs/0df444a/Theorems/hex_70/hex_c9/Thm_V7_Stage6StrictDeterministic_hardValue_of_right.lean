-- Prove2me | Theorems.hex_70.hex_c9.Thm_V7_Stage6StrictDeterministic_hardValue_of_right
-- name    : V7.Stage6StrictDeterministic.hardValue_of_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:20:35.487709+00:00
-- url     : https://prove2.me/theorems/70c92acd-caf5-4058-a802-9fac259ae344
-- title:
--   Stage6 Strict Deterministic: hard Value of right
-- statement:
--   The Stage6 Strict Deterministic construction uses the hard Value of right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L24-L27
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L24-L27

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.hardValue_of_right {eps H z : ℝ} (hH : 0 ≤ H) (hz3 : 3 * H < z) :
    hardValue eps H z = (2 * eps) * z - 4 * (2 * eps) * H := by sorry
