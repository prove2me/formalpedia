-- Prove2me | Theorems.hex_65.hex_5c.Thm_V7_Stage5AboveTwoLower_S5ARepair_hasFDerivAt_lpPower
-- name    : V7.Stage5AboveTwoLower.S5ARepair.hasFDerivAt_lpPower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:04:08.956165+00:00
-- url     : https://prove2.me/theorems/655c7608-e393-5741-8708-49944f663e77
-- title:
--   S5 ARepair: has FDeriv At lp Power
-- statement:
--   The S5 ARepair construction uses the has FDeriv At lp Power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/KernelAmbientNonzero.lean#L17-L45
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/KernelAmbientNonzero.lean#L17-L45

import Definitions.hex_9d.hex_ca.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelLineCalculus
import Definitions.hex_f9.hex_d9.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientNonzero
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLower.S5ARepair.hasFDerivAt_lpPower {r : ℝ} (hr : 1 < r) (x : Point d) :
    HasFDerivAt (O3.lpPower r) (lpPowerFDeriv r x) x := by sorry
