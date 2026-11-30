-- Prove2me | Theorems.hex_50.hex_f5.Thm_O3_runController_accounting
-- name    : O3.runController_accounting
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:23:15.433894+00:00
-- url     : https://prove2.me/theorems/50f55c51-a336-4ad6-88b8-b6419d5e1762
-- title:
--   O3: run Controller accounting
-- statement:
--   The O3 construction uses the run Controller accounting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Controller.lean#L158-L175
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Controller.lean#L158-L175

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_fb.hex_11.Def_O3_Controller
set_option autoImplicit true
open O3

theorem O3.runController_accounting
    (routine : TrialRoutine d) (cfg : ControllerConfig)
    {fuel : ℕ} {state : ControllerState d} (hstate : state.Accounting cfg) :
    match runController routine cfg fuel state with
    | .exhausted state' => state'.Accounting cfg
    | .success finish => finish.Accounting cfg := by sorry
