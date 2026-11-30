-- Prove2me | Theorems.hex_50.hex_93.Thm_V7_Stage5AboveTwoLowerResume_exactPairLocality_lowerKernelPhi
-- name    : V7.Stage5AboveTwoLowerResume.exactPairLocality_lowerKernelPhi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:53:21.010398+00:00
-- url     : https://prove2.me/theorems/5093b933-ed05-43c1-a055-017e556466e4
-- title:
--   Stage5 Above Two Lower Resume: exact Pair Locality lower Kernel Phi
-- statement:
--   The existing differential bridge upgrades the neighbourhood result to
--   the exact value-gradient observation required by the frozen carrier.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalLocalityClosure.lean#L62-L80
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalLocalityClosure.lean#L62-L80

import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Definitions.hex_c5.hex_e7.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalLocalityClosure
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLowerResume.exactPairLocality_lowerKernelPhi
    (kernel : SmoothingKernelData p d) {r theta : ℝ}
    (hr : 2 < r) (hrp : r ≤ p) (htheta : 1 < theta)
    (hthetaUpper : theta < 5 / 4) (htr : 2 * theta < r)
    (hkernelPhi : kernel.phi = lowerKernelPhi r theta)
    (hvalue : ∀ (chi : ℝ), 0 < chi → ∀ (ell : Point d → ℝ),
      O3.IsConvexObjective ell → IsOneLipschitz p ell → ∀ x,
      (kernel.smooth chi ell).value x = localSmoothingValue kernel chi ell x)
    (hgradient : SmoothingCoordinateGradientCore kernel) :
    ∀ (chi : ℝ), 0 < chi → ∀ ell₁ ell₂ : Point d → ℝ,
      O3.IsConvexObjective ell₁ → IsOneLipschitz p ell₁ →
      O3.IsConvexObjective ell₂ → IsOneLipschitz p ell₂ →
      ∀ x, (∀ v, lpNorm p v ≤ chi → ell₁ (x + v) = ell₂ (x + v)) →
        (kernel.smooth chi ell₁).observe x =
          (kernel.smooth chi ell₂).observe x := by sorry
