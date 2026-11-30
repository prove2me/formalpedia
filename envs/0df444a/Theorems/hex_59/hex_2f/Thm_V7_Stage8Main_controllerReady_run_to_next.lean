-- Prove2me | Theorems.hex_59.hex_2f.Thm_V7_Stage8Main_controllerReady_run_to_next
-- name    : V7.Stage8Main.controllerReady_run_to_next
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:24:02.547213+00:00
-- url     : https://prove2.me/theorems/592f8d15-076f-4577-8f4f-d0b46e49bc90
-- title:
--   Stage8 Main: controller Ready run to next
-- statement:
--   The Stage8 Main construction uses the controller Ready run to next property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Refinement.lean#L188-L221
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Refinement.lean#L188-L221

import Definitions.hex_0c.hex_a2.Def_V7_Proofs_Stage8Main_Controller
import Definitions.hex_cc.hex_86.Def_V7_Proofs_Stage8Main_Refinement
set_option autoImplicit true
open V7 V7.Stage8Main

theorem V7.Stage8Main.controllerReady_run_to_next (data : RuntimeData d)
    (state state' : RuntimeControllerState d)
    (pre : List (Observation d))
    (inst : PositiveInstance data.input.p d data.input.x0)
    {spec : LocalRunSpec data state inst}
    {result : O3.RunResult d} {tailFuel : ℕ}
    (hstep : controllerStep data state spec.report = .exhausted state')
    (htail : (currentMethod d).runFuel inst.oracle tailFuel (.controllerReady data state')
      (pre ++ spec.report.trace) = some result) :
    ∃ methodFuel,
      (currentMethod d).runFuel inst.oracle methodFuel (.controllerReady data state) pre =
        some result := by sorry
