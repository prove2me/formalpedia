-- Prove2me | Theorems.hex_c2.hex_58.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lowerKernelPhi_convex
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.lowerKernelPhi_convex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:26:42.404928+00:00
-- url     : https://prove2.me/theorems/c258c74b-786b-4b42-ae84-30f3cb35387f
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: lower Kernel Phi convex
-- statement:
--   Convexity of the concrete kernel follows from norm convexity and convex,
--   monotone real power on the nonnegative half-line.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/KernelConvexity.lean#L38-L65
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/KernelConvexity.lean#L38-L65

import Definitions.hex_60.hex_d2.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_PrimalOptimality
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Definitions.hex_f9.hex_df.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelConvexity
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower

theorem V7.Stage5AboveTwoLowerS5A2Envelope.lowerKernelPhi_convex {r theta : ℝ}
    (hr : 1 ≤ r) (htheta : 1 < theta) {d : ℕ} :
    O3.IsConvexObjective (lowerKernelPhi (d := d) r theta) := by sorry
