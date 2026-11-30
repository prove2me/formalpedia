-- Prove2me | Theorems.hex_55.hex_ee.Thm_V7_Stage5AboveTwoLowerResume_localSmoothingValue_eventually_eq_lowerKernelPhi
-- name    : V7.Stage5AboveTwoLowerResume.localSmoothingValue_eventually_eq_lowerKernelPhi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:53:08.793996+00:00
-- url     : https://prove2.me/theorems/55ee4d6e-1f30-5a18-9a7d-872269162a0c
-- title:
--   Stage5 Above Two Lower Resume: local Smoothing Value eventually eq lower Kernel Phi
-- statement:
--   Uniform outer-quarter minimizer control supplies exactly the
--   nearby-centre stability needed by the existing infimal-locality bridge.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalLocalityClosure.lean#L10-L39
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalLocalityClosure.lean#L10-L39

import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Definitions.hex_c5.hex_e7.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalLocalityClosure
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLowerResume.localSmoothingValue_eventually_eq_lowerKernelPhi
    (kernel : SmoothingKernelData p d) {r theta chi : ℝ}
    (hr : 2 < r) (hrp : r ≤ p) (htheta : 1 < theta)
    (hthetaUpper : theta < 5 / 4) (htr : 2 * theta < r)
    (hchi : 0 < chi) (hkernelPhi : kernel.phi = lowerKernelPhi r theta)
    (ell₁ ell₂ : Point d → ℝ)
    (hlip₁ : IsOneLipschitz p ell₁) (hlip₂ : IsOneLipschitz p ell₂)
    (x : Point d)
    (heq : ∀ u, lpNorm p u ≤ chi → ell₁ (x + u) = ell₂ (x + u)) :
    localSmoothingValue kernel chi ell₁ =ᶠ[nhds x]
      localSmoothingValue kernel chi ell₂ := by sorry
