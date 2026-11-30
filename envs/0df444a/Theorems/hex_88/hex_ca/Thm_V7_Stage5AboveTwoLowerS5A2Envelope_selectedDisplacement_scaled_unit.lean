-- Prove2me | Theorems.hex_88.hex_ca.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_selectedDisplacement_scaled_unit
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.selectedDisplacement_scaled_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:52:52.689803+00:00
-- url     : https://prove2.me/theorems/88ca8974-c877-5f24-8cee-1d73579e873b
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: selected Displacement scaled unit
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the selected Displacement scaled unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/KernelAssembly.lean#L66-L77
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/KernelAssembly.lean#L66-L77

import Definitions.hex_33.hex_47.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeDerivative
import Definitions.hex_da.hex_54.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower.S5AGlobalC2
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.selectedDisplacement_scaled_unit {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) {chi : ℝ} (hchi : 0 < chi)
    (ell : Point d → ℝ) (hlip : IsOneLipschitz p ell) (x : Point d) :
    lpNorm p ((1 / chi) •
      selectedDisplacement (repairKernelBase p d) chi ell x) ≤ 1 := by sorry
