-- Prove2me | Theorems.hex_94.hex_b0.Thm_O3_guardedControllerCore
-- name    : O3.guardedControllerCore
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:35:30.704327+00:00
-- url     : https://prove2.me/theorems/94b008a5-23c8-5b37-aa6b-817952c61ab5
-- title:
--   O3: guarded Controller Core
-- statement:
--   The guarded controller with its finite geometric caps derived internally from
--   the positive scales.  Thus neither termination nor a successful trace is a
--   public input.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Controller.lean#L478-L495
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Controller.lean#L478-L495

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_fb.hex_11.Def_O3_Controller
set_option autoImplicit true
open O3

theorem O3.guardedControllerCore
    (oracle : PairOracle d) (gradientSize : Vec d → ℝ)
    (routine : TrialRoutine d) (cfg : ControllerConfig) (L R : ℝ)
    (hM : 0 < cfg.initialScale) (hG : 0 < cfg.gradientSizeAtStart)
    (hR : 0 ≤ R)
    (hvalid : ∀ state,
      TrialValid oracle gradientSize cfg.eps L R
        (state.scale cfg) (state.radius cfg) (currentTrial routine cfg state)) :
    ∃ fuel finish,
      runController routine cfg fuel (initialControllerState cfg) = .success finish ∧
      finish.Accounting cfg ∧
      finish.HistoryAccounting cfg ∧
      ∃ terminalReport ∈ finish.history,
        WasQueried terminalReport.observations finish.point ∧
        gradientSize (oracle.gradient finish.point) ≤ cfg.eps := by sorry
