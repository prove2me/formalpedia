-- Prove2me | Theorems.hex_7b.hex_27.Thm_O3_guardedControllerWithCaps
-- name    : O3.guardedControllerWithCaps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:23:48.938528+00:00
-- url     : https://prove2.me/theorems/7b27ddcc-dd64-491d-a3ef-00dcea1f7d4f
-- title:
--   O3: guarded Controller With Caps
-- statement:
--   Native formal counterpart of the frozen guarded-controller lemma at the
--   algorithm-semantics layer.  It proves termination from the two finite geometric
--   search caps, returns only a queried successful point, and proves the exact
--   prefix/rejected/terminal call decomposition.  Regime modules discharge
--   `TrialValid` and the numerical cap hypotheses.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Controller.lean#L364-L471
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Controller.lean#L364-L471

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_fb.hex_11.Def_O3_Controller
set_option autoImplicit true
open O3

theorem O3.guardedControllerWithCaps
    (oracle : PairOracle d) (gradientSize : Vec d → ℝ)
    (routine : TrialRoutine d) (cfg : ControllerConfig) (L R : ℝ)
    (caps : ControllerCaps cfg L R)
    (hvalid : ∀ state,
      state.scaleEpoch ≤ caps.scaleCap →
      state.radiusLevel ≤ caps.radiusCap →
      TrialValid oracle gradientSize cfg.eps L R
        (state.scale cfg) (state.radius cfg) (currentTrial routine cfg state)) :
    ∃ fuel finish,
      runController routine cfg fuel (initialControllerState cfg) = .success finish ∧
      finish.Accounting cfg ∧
      finish.HistoryAccounting cfg ∧
      ∃ terminalReport ∈ finish.history,
        WasQueried terminalReport.observations finish.point ∧
        gradientSize (oracle.gradient finish.point) ≤ cfg.eps := by sorry
