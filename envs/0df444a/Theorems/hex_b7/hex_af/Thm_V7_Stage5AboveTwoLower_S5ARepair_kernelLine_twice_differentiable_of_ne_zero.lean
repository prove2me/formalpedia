-- Prove2me | Theorems.hex_b7.hex_af.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelLine_twice_differentiable_of_ne_zero
-- name    : V7.Stage5AboveTwoLower.S5ARepair.kernelLine_twice_differentiable_of_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:39:50.681848+00:00
-- url     : https://prove2.me/theorems/b7afac49-cc51-4060-a90e-5108b02e2ac3
-- title:
--   S5 ARepair: kernel Line twice differentiable of ne zero
-- statement:
--   The S5 ARepair construction uses the kernel Line twice differentiable of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/KernelLineCalculus.lean#L94-L102
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/KernelLineCalculus.lean#L94-L102

import Definitions.hex_ff.hex_30.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
import Definitions.hex_17.hex_fe.Def_V7_Proofs_Stage5AboveTwoLower_KernelElementary
import Definitions.hex_63.hex_07.Def_O3_Stage2RouteA
import Definitions.hex_9d.hex_ca.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelLineCalculus
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
open O3.Stage2RouteA

theorem V7.Stage5AboveTwoLower.S5ARepair.kernelLine_twice_differentiable_of_ne_zero {r theta : ℝ}
    (hr : 2 < r) (x h : Point d) (t : ℝ)
    (hz : x + t • h ≠ 0) :
    HasDerivAt (kernelLine r theta x h)
        (kernelLineGradient r theta x h t) t ∧
      HasDerivAt (kernelLineGradient r theta x h)
        (kernelLineHessian r theta x h t) t := by sorry
