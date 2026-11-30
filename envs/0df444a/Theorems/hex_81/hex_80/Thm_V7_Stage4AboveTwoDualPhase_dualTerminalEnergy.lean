-- Prove2me | Theorems.hex_81.hex_80.Thm_V7_Stage4AboveTwoDualPhase_dualTerminalEnergy
-- name    : V7.Stage4AboveTwoDualPhase.dualTerminalEnergy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:13.520452+00:00
-- url     : https://prove2.me/theorems/81805f64-a388-4f0b-b4f8-bc08b92f4c8c
-- title:
--   Stage4 Above Two Dual Phase: dual Terminal Energy
-- statement:
--   The Stage4 Above Two Dual Phase construction uses the dual Terminal Energy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/DualEnergy.lean#L784-L998
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/DualEnergy.lean#L784-L998

import Definitions.hex_43.hex_ed.Def_V7_Proofs_Stage4AboveTwoPrimalRepair_Closure
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage4AboveTwoDualPhase

theorem V7.Stage4AboveTwoDualPhase.dualTerminalEnergy (p : ℝ) (hp : 2 < p) (n : ℕ)
    (data : AboveDualPhaseData p d n)
    (hass : AboveDualPhaseAssumptions data) :
    aboveHstar p (data.oracle.gradient (data.q n)) ≤
      (data.oracle.value (data.q 0) -
        sInf (Set.range data.oracle.value)) / data.u n +
      aboveErrorSum p n data.u data.dw := by sorry
