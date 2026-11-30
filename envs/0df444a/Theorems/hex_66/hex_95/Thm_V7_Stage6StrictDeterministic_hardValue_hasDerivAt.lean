-- Prove2me | Theorems.hex_66.hex_95.Thm_V7_Stage6StrictDeterministic_hardValue_hasDerivAt
-- name    : V7.Stage6StrictDeterministic.hardValue_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:26:27.693034+00:00
-- url     : https://prove2.me/theorems/6695d67f-1e95-480f-970f-acd78b326230
-- title:
--   Stage6 Strict Deterministic: hard Value has Deriv At
-- statement:
--   The literal frozen affine--quadratic--affine value has the literal frozen
--   piecewise derivative, including both seams.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L83-L200
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L83-L200

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.hardValue_hasDerivAt {eps H : ℝ} (hH : 0 < H) (z : ℝ) :
    HasDerivAt (hardValue eps H) (hardSlope eps H z) z := by sorry
