-- Prove2me | Theorems.hex_4d.hex_56.Thm_V7_Stage5AboveTwoLower_lowerKernelPhi_strict_of_one_lt_norm_power
-- name    : V7.Stage5AboveTwoLower.lowerKernelPhi_strict_of_one_lt_norm_power
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:39:09.774305+00:00
-- url     : https://prove2.me/theorems/4d561966-861d-4afd-b1ad-e66fc45a285d
-- title:
--   Stage5 Above Two Lower: lower Kernel Phi strict of one lt norm power
-- statement:
--   The Stage5 Above Two Lower construction uses the lower Kernel Phi strict of one lt norm power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLower/KernelElementary.lean#L29-L34
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLower/KernelElementary.lean#L29-L34

import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Definitions.hex_08.hex_0e.Def_O3_GeometryExperimental
import Definitions.hex_17.hex_fe.Def_V7_Proofs_Stage5AboveTwoLower_KernelElementary
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower

theorem V7.Stage5AboveTwoLower.lowerKernelPhi_strict_of_one_lt_norm_power {r0 theta : ℝ}
    (hr0 : 0 < r0) (x : Point d)
    (hx : 1 < (lpNorm r0 x) ^ (2 * theta)) :
    1 < lowerKernelPhi r0 theta x := by sorry
