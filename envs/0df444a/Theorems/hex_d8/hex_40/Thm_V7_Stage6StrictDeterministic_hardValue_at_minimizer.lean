-- Prove2me | Theorems.hex_d8.hex_40.Thm_V7_Stage6StrictDeterministic_hardValue_at_minimizer
-- name    : V7.Stage6StrictDeterministic.hardValue_at_minimizer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:44:16.861333+00:00
-- url     : https://prove2.me/theorems/d84035c8-eceb-48d0-8a9a-049d15e6de46
-- title:
--   Stage6 Strict Deterministic: hard Value at minimizer
-- statement:
--   The Stage6 Strict Deterministic construction uses the hard Value at minimizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L304-L308
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L304-L308

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.hardValue_at_minimizer {eps H : ℝ} (hH : 0 < H) :
    hardValue eps H (2 * H) = -3 * eps * H := by sorry
