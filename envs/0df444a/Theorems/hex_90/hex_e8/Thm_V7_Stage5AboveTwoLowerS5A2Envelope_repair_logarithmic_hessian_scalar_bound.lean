-- Prove2me | Theorems.hex_90.hex_e8.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repair_logarithmic_hessian_scalar_bound
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.repair_logarithmic_hessian_scalar_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:53:38.433256+00:00
-- url     : https://prove2.me/theorems/90e8f46d-7828-4407-a442-daeca7179284
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: repair logarithmic hessian scalar bound
-- statement:
--   The repaired parameter leaves enough slack to absorb both occurrences of
--   the logarithmic-regime finite-dimensional norm conversion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/DimensionControl.lean#L48-L87
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/DimensionControl.lean#L48-L87

import Definitions.hex_6e.hex_3f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelCocoercivity
import Definitions.hex_4e.hex_0d.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_QuadraticBound
import Definitions.hex_42.hex_81.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_DimensionControl
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower.S5AGlobalC2

theorem V7.Stage5AboveTwoLowerS5A2Envelope.repair_logarithmic_hessian_scalar_bound {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) (hregime : ¬ p ≤ 3 * Real.log d) :
    4 * repairTheta p d * (kernelR0 p d - 1) *
        Real.exp (2 * repairTheta p d / 3) ≤
      15 * Real.exp (2 / 3) * Real.log d := by sorry
