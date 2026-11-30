-- Prove2me | Theorems.hex_7e.hex_87.Thm_V7_Stage5AboveTwoLowerResume_lowerKernelPhi_radial
-- name    : V7.Stage5AboveTwoLowerResume.lowerKernelPhi_radial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:30:17.70661+00:00
-- url     : https://prove2.me/theorems/7e87d25e-a5c5-4d3f-b656-bd1a334ada68
-- title:
--   Stage5 Above Two Lower Resume: lower Kernel Phi radial
-- statement:
--   Concrete all-radii barrier for the current `lowerKernelPhi`.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L135-L140
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L135-L140

import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower

theorem V7.Stage5AboveTwoLowerResume.lowerKernelPhi_radial {p r theta : ℝ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (htheta : 1 < theta) {d : ℕ} :
    ∀ u : Point d, 1 ≤ lpNorm p u →
      lpNorm p u < lowerKernelPhi r theta u := by sorry
