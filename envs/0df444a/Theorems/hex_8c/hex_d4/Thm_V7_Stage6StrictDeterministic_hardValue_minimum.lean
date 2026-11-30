-- Prove2me | Theorems.hex_8c.hex_d4.Thm_V7_Stage6StrictDeterministic_hardValue_minimum
-- name    : V7.Stage6StrictDeterministic.hardValue_minimum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:32:45.909849+00:00
-- url     : https://prove2.me/theorems/8cd4814a-86fc-4169-804a-e7a1116ba028
-- title:
--   Stage6 Strict Deterministic: hard Value minimum
-- statement:
--   The Stage6 Strict Deterministic construction uses the hard Value minimum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L310-L328
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L310-L328

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.hardValue_minimum {eps H : ℝ} (heps : 0 < eps) (hH : 0 < H)
    (z : ℝ) : hardValue eps H (2 * H) ≤ hardValue eps H z := by sorry
