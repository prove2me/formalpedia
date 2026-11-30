-- Prove2me | Theorems.hex_7e.hex_95.Thm_O3_controllerNext_wellFounded
-- name    : O3.controllerNext_wellFounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:23:39.336322+00:00
-- url     : https://prove2.me/theorems/7e951ff0-13e3-4327-8c89-835279469c80
-- title:
--   O3: controller Next well Founded
-- statement:
--   The O3 construction uses the controller Next well Founded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Controller.lean#L321-L337
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Controller.lean#L321-L337

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_fb.hex_11.Def_O3_Controller
set_option autoImplicit true
open O3

theorem O3.controllerNext_wellFounded
    (oracle : PairOracle d) (gradientSize : Vec d → ℝ)
    (routine : TrialRoutine d) (cfg : ControllerConfig) (L R : ℝ)
    (caps : ControllerCaps cfg L R)
    (hvalid : ∀ state,
      state.scaleEpoch ≤ caps.scaleCap →
      state.radiusLevel ≤ caps.radiusCap →
      TrialValid oracle gradientSize cfg.eps L R
        (state.scale cfg) (state.radius cfg) (currentTrial routine cfg state)) :
    WellFounded (fun state' state : ControllerState d =>
      state.scaleEpoch ≤ caps.scaleCap ∧
      state.radiusLevel ≤ caps.radiusCap ∧
      ControllerNext routine cfg state' state) := by sorry
