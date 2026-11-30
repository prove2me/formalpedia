-- Prove2me | Theorems.hex_74.hex_26.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_s5a2_envelope_derivative_smoothness_closed
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.s5a2_envelope_derivative_smoothness_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:50:19.027907+00:00
-- url     : https://prove2.me/theorems/74265fe0-bdb2-4d46-a43e-6231d7db63bc
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: s5a2 envelope derivative smoothness closed
-- statement:
--   S5-A2 closure package, separated from the remaining signed-equivariance
--   clauses of the full S5-A carrier.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/Closure.lean#L63-L83
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/Closure.lean#L63-L83

import Definitions.hex_da.hex_54.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
import Definitions.hex_c5.hex_e7.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalLocalityClosure
import Definitions.hex_0c.hex_9f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Closure
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.s5a2_envelope_derivative_smoothness_closed {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    (∀ (chi : ℝ), 0 < chi → ∀ (ell : Point d → ℝ),
      O3.IsConvexObjective ell → IsOneLipschitz p ell → ∀ x,
      ((repairKernel p d).smooth chi ell).value x =
        localSmoothingValue (repairKernel p d) chi ell x) ∧
    SmoothingCoordinateGradientCore (repairKernel p d) ∧
    (∀ (chi : ℝ), 0 < chi → ∀ ell : Point d → ℝ,
      O3.IsConvexObjective ell → IsOneLipschitz p ell →
      IsLpSmooth p ((repairKernel p d).Mpd / chi)
        ((repairKernel p d).smooth chi ell)) ∧
    (∀ (chi : ℝ), 0 < chi → ∀ ell₁ ell₂ : Point d → ℝ,
      O3.IsConvexObjective ell₁ → IsOneLipschitz p ell₁ →
      O3.IsConvexObjective ell₂ → IsOneLipschitz p ell₂ →
      ∀ x, (∀ v, lpNorm p v ≤ chi → ell₁ (x + v) = ell₂ (x + v)) →
        ((repairKernel p d).smooth chi ell₁).observe x =
          ((repairKernel p d).smooth chi ell₂).observe x) := by sorry
