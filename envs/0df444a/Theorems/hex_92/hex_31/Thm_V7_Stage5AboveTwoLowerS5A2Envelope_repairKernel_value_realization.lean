-- Prove2me | Theorems.hex_92.hex_31.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_value_realization
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.repairKernel_value_realization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:41:55.573577+00:00
-- url     : https://prove2.me/theorems/92313fe6-2310-488b-8601-bc337ccccd1d
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: repair Kernel value realization
-- statement:
--   The constructed oracle value is the literal frozen infimal convolution.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/Closure.lean#L16-L22
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/Closure.lean#L16-L22

import Definitions.hex_da.hex_54.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
import Definitions.hex_c5.hex_e7.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalLocalityClosure
import Definitions.hex_0c.hex_9f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Closure
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.repairKernel_value_realization {p : ℝ} {d : ℕ} :
    ∀ (chi : ℝ), 0 < chi → ∀ (ell : Point d → ℝ),
      O3.IsConvexObjective ell → IsOneLipschitz p ell → ∀ x,
      ((repairKernel p d).smooth chi ell).value x =
        localSmoothingValue (repairKernel p d) chi ell x := by sorry
