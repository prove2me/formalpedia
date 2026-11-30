-- Prove2me | Theorems.hex_d3.hex_f5.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_convexOn_lpNorm
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.convexOn_lpNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:26:10.367235+00:00
-- url     : https://prove2.me/theorems/d3f51492-bcd4-4f3a-8078-6a7bacde40f4
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: convex On lp Norm
-- statement:
--   Convexity of the literal finite-dimensional `lpNorm`, kept in the same
--   representation as the frozen carrier.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/KernelConvexity.lean#L22-L34
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/KernelConvexity.lean#L22-L34

import Definitions.hex_60.hex_d2.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_PrimalOptimality
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Definitions.hex_f9.hex_df.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelConvexity
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower

theorem V7.Stage5AboveTwoLowerS5A2Envelope.convexOn_lpNorm {p : ℝ} (hp : 1 ≤ p) {d : ℕ} :
    ConvexOn ℝ Set.univ (lpNorm p : Point d → ℝ) := by sorry
