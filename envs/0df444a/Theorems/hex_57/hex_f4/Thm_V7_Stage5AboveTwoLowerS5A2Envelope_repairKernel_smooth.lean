-- Prove2me | Theorems.hex_57.hex_f4.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_smooth
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.repairKernel_smooth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:43:32.062039+00:00
-- url     : https://prove2.me/theorems/57f4b926-9946-428b-8a17-aacbcb5c3676
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: repair Kernel smooth
-- statement:
--   Exact frozen `Mpd/chi` smoothness, with no ambient conversion in the
--   final estimate.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/Closure.lean#L34-L42
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/Closure.lean#L34-L42

import Definitions.hex_da.hex_54.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
import Definitions.hex_c5.hex_e7.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalLocalityClosure
import Definitions.hex_0c.hex_9f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Closure
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.repairKernel_smooth {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    ∀ (chi : ℝ), 0 < chi → ∀ ell : Point d → ℝ,
      O3.IsConvexObjective ell → IsOneLipschitz p ell →
      IsLpSmooth p ((repairKernel p d).Mpd / chi)
        ((repairKernel p d).smooth chi ell) := by sorry
