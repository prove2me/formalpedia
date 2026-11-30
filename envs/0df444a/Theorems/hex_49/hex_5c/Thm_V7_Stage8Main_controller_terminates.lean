-- Prove2me | Theorems.hex_49.hex_5c.Thm_V7_Stage8Main_controller_terminates
-- name    : V7.Stage8Main.controller_terminates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:13:51.292538+00:00
-- url     : https://prove2.me/theorems/495c4863-bc5d-5f94-a2d4-05f6d6b89e85
-- title:
--   Stage8 Main: controller terminates
-- statement:
--   The Stage8 Main construction uses the controller terminates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Controller.lean#L131-L215
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Controller.lean#L131-L215

import Definitions.hex_79.hex_17.Def_V7_Proofs_Stage8Main_LocalSpec
import Definitions.hex_fb.hex_11.Def_O3_Controller
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_0c.hex_a2.Def_V7_Proofs_Stage8Main_Controller
set_option autoImplicit true
open V7 V7.Stage8Main

theorem V7.Stage8Main.controller_terminates (data : RuntimeData d)
    (inst : PositiveInstance data.input.p d data.input.x0)
    (hcached : data.cached.observation = inst.oracle.observe data.input.x0)
    (hlarge : data.input.eps < lpNorm (conjugateExponent data.input.p)
      (inst.oracle.gradient data.input.x0)) :
    ∃ fuel finish,
      runController data inst hcached hlarge fuel initialRuntimeControllerState =
        .success finish := by sorry
