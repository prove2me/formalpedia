-- Prove2me | Theorems.hex_7c.hex_a4.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repair_kernelHessian_unit_bound
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.repair_kernelHessian_unit_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:32:42.839801+00:00
-- url     : https://prove2.me/theorems/7ca46053-81df-4388-80fd-f16e8304380b
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: repair kernel Hessian unit bound
-- statement:
--   The literal repaired kernel Hessian obeys the exact frozen two-regime
--   constant on the physical unit `ell_p` ball.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/DimensionControl.lean#L91-L198
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/DimensionControl.lean#L91-L198

import Definitions.hex_6e.hex_3f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelCocoercivity
import Definitions.hex_4e.hex_0d.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_QuadraticBound
import Definitions.hex_42.hex_81.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_DimensionControl
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower.S5AGlobalC2

theorem V7.Stage5AboveTwoLowerS5A2Envelope.repair_kernelHessian_unit_bound {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) (z e : Point d)
    (hz : lpNorm p z ≤ 1) :
    O3.pairing e
        (kernelHessian (kernelR0 p d) (repairTheta p d) z e) ≤
      (if p ≤ 3 * Real.log d then 5 * p
       else 15 * Real.exp (2 / 3) * Real.log d) *
        lpNorm p e ^ (2 : ℕ) := by sorry
