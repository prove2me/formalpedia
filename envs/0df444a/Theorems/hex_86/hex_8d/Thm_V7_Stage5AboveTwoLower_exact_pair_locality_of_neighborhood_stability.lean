-- Prove2me | Theorems.hex_86.hex_8d.Thm_V7_Stage5AboveTwoLower_exact_pair_locality_of_neighborhood_stability
-- name    : V7.Stage5AboveTwoLower.exact_pair_locality_of_neighborhood_stability
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:59:25.207516+00:00
-- url     : https://prove2.me/theorems/868dcf3f-0983-536c-b406-da2782f6f88e
-- title:
--   Stage5 Above Two Lower: exact pair locality of neighborhood stability
-- statement:
--   Neighbourhood stability plus the already required coordinate-gradient
--   interface is sufficient for the frozen exact value-gradient locality clause.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLower/LocalityBridge.lean#L49-L63
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLower/LocalityBridge.lean#L49-L63

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Definitions.hex_11.hex_12.Def_V7_Proofs_Stage5AboveTwoLower_LocalityBridge
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower

theorem V7.Stage5AboveTwoLower.exact_pair_locality_of_neighborhood_stability
    (kernel : SmoothingKernelData p d)
    (hgradient : SmoothingCoordinateGradientCore kernel)
    (hstable : LocalSmoothingNeighborhoodStability kernel) :
    ∀ (chi : ℝ), 0 < chi → ∀ ell₁ ell₂ : Point d → ℝ,
      O3.IsConvexObjective ell₁ → IsOneLipschitz p ell₁ →
      O3.IsConvexObjective ell₂ → IsOneLipschitz p ell₂ →
      ∀ x, (∀ v, lpNorm p v ≤ chi → ell₁ (x + v) = ell₂ (x + v)) →
        (kernel.smooth chi ell₁).observe x =
          (kernel.smooth chi ell₂).observe x := by sorry
