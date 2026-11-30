-- Prove2me | Theorems.hex_aa.hex_66.Thm_V7_Stage8Main_controllerReady_run_to_done
-- name    : V7.Stage8Main.controllerReady_run_to_done
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:19:29.191453+00:00
-- url     : https://prove2.me/theorems/aa6616d2-7013-5507-a0ef-a0f752789490
-- title:
--   Stage8 Main: controller Ready run to done
-- statement:
--   The Stage8 Main construction uses the controller Ready run to done property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Refinement.lean#L155-L186
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Refinement.lean#L155-L186

import Definitions.hex_0c.hex_a2.Def_V7_Proofs_Stage8Main_Controller
import Definitions.hex_cc.hex_86.Def_V7_Proofs_Stage8Main_Refinement
set_option autoImplicit true
open V7 V7.Stage8Main

theorem V7.Stage8Main.controllerReady_run_to_done (data : RuntimeData d)
    (state : RuntimeControllerState d)
    (pre : List (Observation d))
    (inst : PositiveInstance data.input.p d data.input.x0)
    {spec : LocalRunSpec data state inst}
    {finish : RuntimeFinish d}
    (hstep : controllerStep data state spec.report = .success finish) :
    ∃ methodFuel,
      (currentMethod d).runFuel inst.oracle methodFuel (.controllerReady data state) pre =
        some { returned := finish.returned, queries := pre ++ spec.report.trace } := by sorry
