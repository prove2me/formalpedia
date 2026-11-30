-- Prove2me | Theorems.hex_be.hex_da.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lpNorm_kernelR0_le_exp_mul_lpNorm
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.lpNorm_kernelR0_le_exp_mul_lpNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:52:02.725584+00:00
-- url     : https://prove2.me/theorems/beda8164-e2b8-5713-b855-0d5db3a0076b
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: lp Norm kernel R0 le exp mul lp Norm
-- statement:
--   In the logarithmic regime the finite-dimensional norm conversion costs
--   only the fixed factor `exp (1/3)`.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/DimensionControl.lean#L19-L44
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/DimensionControl.lean#L19-L44

import Definitions.hex_6e.hex_3f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelCocoercivity
import Definitions.hex_4e.hex_0d.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_QuadraticBound
import Definitions.hex_42.hex_81.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_DimensionControl
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower.S5AGlobalC2

theorem V7.Stage5AboveTwoLowerS5A2Envelope.lpNorm_kernelR0_le_exp_mul_lpNorm {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) (hregime : ¬ p ≤ 3 * Real.log d)
    (x : Point d) :
    lpNorm (kernelR0 p d) x ≤ Real.exp (1 / 3) * lpNorm p x := by sorry
