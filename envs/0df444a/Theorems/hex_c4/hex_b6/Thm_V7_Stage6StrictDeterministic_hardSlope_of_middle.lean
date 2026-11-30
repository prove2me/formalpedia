-- Prove2me | Theorems.hex_c4.hex_b6.Thm_V7_Stage6StrictDeterministic_hardSlope_of_middle
-- name    : V7.Stage6StrictDeterministic.hardSlope_of_middle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:44:24.550803+00:00
-- url     : https://prove2.me/theorems/c4b641b2-b26a-4972-ab0b-f99e7ae8b4d0
-- title:
--   Stage6 Strict Deterministic: hard Slope of middle
-- statement:
--   The Stage6 Strict Deterministic construction uses the hard Slope of middle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L32-L34
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L32-L34

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.hardSlope_of_middle {eps H z : ℝ} (hzH : H < z) (hz3 : z ≤ 3 * H) :
    hardSlope eps H z = (2 * eps) * (z / H - 2) := by sorry
