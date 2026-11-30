-- Prove2me | Theorems.hex_b4.hex_70.Thm_V7_abovePrimalTerminalGap
-- name    : V7.abovePrimalTerminalGap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:50:57.271287+00:00
-- url     : https://prove2.me/theorems/b47009ae-3005-5c80-8510-b89c89a1bd7c
-- title:
--   V7: above Primal Terminal Gap
-- statement:
--   The V7 construction uses the above Primal Terminal Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoPrimalRepair/PrimalEnergy.lean#L716-L722
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoPrimalRepair/PrimalEnergy.lean#L716-L722

import Definitions.hex_89.hex_91.Def_V7_Proofs_Stage4AboveTwo_PrimalResidual
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_59.hex_dd.Def_V7_Proofs_Stage4AboveTwoPrimalRepair_PrimalEnergy
set_option autoImplicit true
open V7

theorem V7.abovePrimalTerminalGap :
    ∀ (p : ℝ), 2 < p → ∀ (d n : ℕ) (data : AbovePrimalPhaseData p d n),
      AbovePrimalPhaseAssumptions data → ∀ z,
      data.oracle.value z = data.fstar →
      data.oracle.value (data.x n) - data.fstar ≤
        (aboveH p z + aboveErrorSum p n data.u data.dw) / data.u n := by sorry
