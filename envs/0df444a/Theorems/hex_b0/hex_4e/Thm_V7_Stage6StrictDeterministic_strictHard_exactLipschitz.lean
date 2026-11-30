-- Prove2me | Theorems.hex_b0.hex_4e.Thm_V7_Stage6StrictDeterministic_strictHard_exactLipschitz
-- name    : V7.Stage6StrictDeterministic.strictHard_exactLipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:33:31.569286+00:00
-- url     : https://prove2.me/theorems/b04ebbbc-fdad-57e9-97f3-f8ad4023f2a6
-- title:
--   Stage6 Strict Deterministic: strict Hard exact Lipschitz
-- statement:
--   The Stage6 Strict Deterministic construction uses the strict Hard exact Lipschitz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/HardInstance.lean#L129-L154
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/HardInstance.lean#L129-L154

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.strictHard_exactLipschitz {eps H : ℝ} (x0 : StrictPoint)
    (heps : 0 < eps) (hH : 0 < H) :
    ExactGradientLipschitzConstant (hardOracle eps x0 H) ((2 * eps) / H) := by sorry
