-- Prove2me | Theorems.hex_a2.hex_e8.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_pairing_kernelHessian_eq
-- name    : V7.Stage5AboveTwoLower.S5AGlobalC2.pairing_kernelHessian_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:51:39.211248+00:00
-- url     : https://prove2.me/theorems/a2e855a3-fa07-57e4-97a4-7eeb45cbd1e8
-- title:
--   S5 AGlobal C2: pairing kernel Hessian eq
-- statement:
--   The S5 AGlobal C2 construction uses the pairing kernel Hessian eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/QuadraticBound.lean#L17-L53
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/QuadraticBound.lean#L17-L53

import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_4e.hex_0d.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_QuadraticBound
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AHessianContinuity

theorem V7.Stage5AboveTwoLower.S5AGlobalC2.pairing_kernelHessian_eq {r theta : ℝ} {d : ℕ} (x e : Point d) :
    O3.pairing e (kernelHessian r theta x e) =
      (4 * theta * (2 * theta / r - 1) * r *
          O3.lpPower r x ^ (2 * theta / r - 2) *
          O3.pairing (O3.powerDualityMap r x) e ^ (2 : ℕ)) +
        (4 * theta * (r - 1) * O3.lpPower r x ^ (2 * theta / r - 1) *
          (∑ i, |x i| ^ (r - 2) * e i ^ (2 : ℕ))) := by sorry
