-- Prove2me | Theorems.hex_b4.hex_8c.Thm_V7_Stage6StrictDeterministic_strictHard_radius
-- name    : V7.Stage6StrictDeterministic.strictHard_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:33:39.268774+00:00
-- url     : https://prove2.me/theorems/b48c78e7-9dd7-50c1-9a4d-95aa4f9fb211
-- title:
--   Stage6 Strict Deterministic: strict Hard radius
-- statement:
--   The Stage6 Strict Deterministic construction uses the strict Hard radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/HardInstance.lean#L156-L158
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/HardInstance.lean#L156-L158

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.strictHard_radius (x0 : StrictPoint) {H : ℝ} (hH : 0 < H) :
    |hardMinimizer x0 H 0 - x0 0| = 2 * H := by sorry
