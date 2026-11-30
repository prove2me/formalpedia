-- Prove2me | Theorems.hex_a6.hex_ac.Thm_V7_Stage5AboveTwoLowerResume_neighborhoodStability_lowerKernelPhi
-- name    : V7.Stage5AboveTwoLowerResume.neighborhoodStability_lowerKernelPhi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:53:17.178426+00:00
-- url     : https://prove2.me/theorems/a6ac8fd9-9c5c-5362-92ca-34a5daa3c76c
-- title:
--   Stage5 Above Two Lower Resume: neighborhood Stability lower Kernel Phi
-- statement:
--   The concrete kernel and the frozen value-realization clause imply the
--   full neighbourhood-stability interface.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalLocalityClosure.lean#L43-L58
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalLocalityClosure.lean#L43-L58

import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Definitions.hex_c5.hex_e7.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalLocalityClosure
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLowerResume.neighborhoodStability_lowerKernelPhi
    (kernel : SmoothingKernelData p d) {r theta : ℝ}
    (hr : 2 < r) (hrp : r ≤ p) (htheta : 1 < theta)
    (hthetaUpper : theta < 5 / 4) (htr : 2 * theta < r)
    (hkernelPhi : kernel.phi = lowerKernelPhi r theta)
    (hvalue : ∀ (chi : ℝ), 0 < chi → ∀ (ell : Point d → ℝ),
      O3.IsConvexObjective ell → IsOneLipschitz p ell → ∀ x,
      (kernel.smooth chi ell).value x = localSmoothingValue kernel chi ell x) :
    LocalSmoothingNeighborhoodStability kernel := by sorry
