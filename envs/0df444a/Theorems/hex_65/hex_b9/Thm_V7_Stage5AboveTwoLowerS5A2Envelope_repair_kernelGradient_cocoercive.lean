-- Prove2me | Theorems.hex_65.hex_b9.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repair_kernelGradient_cocoercive
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.repair_kernelGradient_cocoercive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:53:19.222622+00:00
-- url     : https://prove2.me/theorems/65b963d1-2588-42c1-8d02-29ca7cf69902
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: repair kernel Gradient cocoercive
-- statement:
--   Exact cocoercivity with the frozen two-regime `Mpd`.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/DimensionControl.lean#L201-L218
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/DimensionControl.lean#L201-L218

import Definitions.hex_6e.hex_3f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelCocoercivity
import Definitions.hex_4e.hex_0d.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_QuadraticBound
import Definitions.hex_42.hex_81.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_DimensionControl
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower.S5AGlobalC2

theorem V7.Stage5AboveTwoLowerS5A2Envelope.repair_kernelGradient_cocoercive {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    KernelCocoerciveOnUnit p
      (if p ≤ 3 * Real.log d then 5 * p
       else 15 * Real.exp (2 / 3) * Real.log d)
      (kernelGradientVector (d := d) (kernelR0 p d) (repairTheta p d)) := by sorry
