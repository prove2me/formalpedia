-- Prove2me | Theorems.hex_99.hex_45.Thm_V7_aboveDualTerminalEnergy
-- name    : V7.aboveDualTerminalEnergy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:35.111651+00:00
-- url     : https://prove2.me/theorems/9945faba-7a15-5123-bf46-b788004c1ef0
-- title:
--   V7: above Dual Terminal Energy
-- statement:
--   The V7 construction uses the above Dual Terminal Energy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/DualEnergy.lean#L1012-L1019
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/DualEnergy.lean#L1012-L1019

import Definitions.hex_43.hex_ed.Def_V7_Proofs_Stage4AboveTwoPrimalRepair_Closure
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
set_option autoImplicit true
open scoped BigOperators
open V7

theorem V7.aboveDualTerminalEnergy (p : ℝ) (hp : 2 < p) (n : ℕ)
    (data : AboveDualPhaseData p d n)
    (hass : AboveDualPhaseAssumptions data) :
    aboveHstar p (data.oracle.gradient (data.q n)) ≤
      (data.oracle.value (data.q 0) -
        sInf (Set.range data.oracle.value)) / data.u n +
      aboveErrorSum p n data.u data.dw := by sorry
