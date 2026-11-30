-- Prove2me | Theorems.hex_9e.hex_e9.Thm_V7_Stage6StrictDeterministic_hardValue_eq_minimizer_iff
-- name    : V7.Stage6StrictDeterministic.hardValue_eq_minimizer_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:32:40.022887+00:00
-- url     : https://prove2.me/theorems/9ee96b41-139a-5956-a3b2-68df2ac45624
-- title:
--   Stage6 Strict Deterministic: hard Value eq minimizer iff
-- statement:
--   The Stage6 Strict Deterministic construction uses the hard Value eq minimizer iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L330-L354
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L330-L354

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.hardValue_eq_minimizer_iff {eps H : ℝ} (heps : 0 < eps) (hH : 0 < H)
    (z : ℝ) : hardValue eps H z = hardValue eps H (2 * H) ↔ z = 2 * H := by sorry
