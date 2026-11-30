-- Prove2me | Theorems.hex_ab.hex_6e.Thm_V7_Stage5AboveTwoLower_S5ARepair_hasDerivAt_kernelLine_of_ne_zero
-- name    : V7.Stage5AboveTwoLower.S5ARepair.hasDerivAt_kernelLine_of_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:46:50.920316+00:00
-- url     : https://prove2.me/theorems/ab6ea647-76c3-42b7-bcd1-9f2280fa0a39
-- title:
--   S5 ARepair: has Deriv At kernel Line of ne zero
-- statement:
--   The S5 ARepair construction uses the has Deriv At kernel Line of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/KernelLineCalculus.lean#L38-L59
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/KernelLineCalculus.lean#L38-L59

import Definitions.hex_ff.hex_30.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
import Definitions.hex_17.hex_fe.Def_V7_Proofs_Stage5AboveTwoLower_KernelElementary
import Definitions.hex_63.hex_07.Def_O3_Stage2RouteA
import Definitions.hex_9d.hex_ca.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelLineCalculus
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
open O3.Stage2RouteA

theorem V7.Stage5AboveTwoLower.S5ARepair.hasDerivAt_kernelLine_of_ne_zero {r theta : ℝ}
    (hr : 1 < r) (x h : Point d) (t : ℝ)
    (hz : x + t • h ≠ 0) :
    HasDerivAt (kernelLine r theta x h)
      (kernelLineGradient r theta x h t) t := by sorry
