-- Prove2me | Theorems.hex_d7.hex_75.Thm_V7_Stage4AboveTwoPrimalRepair_terminalGap
-- name    : V7.Stage4AboveTwoPrimalRepair.terminalGap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:27:29.295863+00:00
-- url     : https://prove2.me/theorems/d7751473-b347-427a-866a-867178d2fd04
-- title:
--   Stage4 Above Two Primal Repair: terminal Gap
-- statement:
--   The Stage4 Above Two Primal Repair construction uses the terminal Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoPrimalRepair/PrimalEnergy.lean#L687-L710
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoPrimalRepair/PrimalEnergy.lean#L687-L710

import Definitions.hex_89.hex_91.Def_V7_Proofs_Stage4AboveTwo_PrimalResidual
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_59.hex_dd.Def_V7_Proofs_Stage4AboveTwoPrimalRepair_PrimalEnergy
set_option autoImplicit true
open V7 V7.Stage4AboveTwoPrimalRepair

theorem V7.Stage4AboveTwoPrimalRepair.terminalGap :
    ∀ (p : ℝ), 2 < p → ∀ (d n : ℕ) (data : AbovePrimalPhaseData p d n),
      AbovePrimalPhaseAssumptions data → ∀ z,
      data.oracle.value z = data.fstar →
      data.oracle.value (data.x n) - data.fstar ≤
        (aboveH p z + aboveErrorSum p n data.u data.dw) / data.u n := by sorry
