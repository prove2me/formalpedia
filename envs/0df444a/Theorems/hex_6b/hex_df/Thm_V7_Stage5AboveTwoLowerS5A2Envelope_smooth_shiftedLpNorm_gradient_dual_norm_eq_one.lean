-- Prove2me | Theorems.hex_6b.hex_df.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_smooth_shiftedLpNorm_gradient_dual_norm_eq_one
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.smooth_shiftedLpNorm_gradient_dual_norm_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:12:59.612822+00:00
-- url     : https://prove2.me/theorems/6bdfc879-c299-490e-895b-cf589366ff38
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: smooth shifted Lp Norm gradient dual norm eq one
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the smooth shifted Lp Norm gradient dual norm eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OutsideGradient.lean#L166-L226
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OutsideGradient.lean#L166-L226

import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Definitions.hex_fa.hex_38.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OutsideGradient
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.smooth_shiftedLpNorm_gradient_dual_norm_eq_one
    (kernel : SmoothingKernelData p d) (hp : 1 < p)
    {chi : ℝ} (hchi : 0 < chi)
    (hkernel : SmoothingKernelAssumptions kernel)
    {x : Point d} (hx : chi < lpNorm p x) :
    lpNorm (conjugateExponent p)
      ((kernel.smooth chi (fun z => lpNorm p z - 3 / 2)).gradient x) = 1 := by sorry
