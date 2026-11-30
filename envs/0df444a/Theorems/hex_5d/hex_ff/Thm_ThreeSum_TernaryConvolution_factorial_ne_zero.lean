-- Prove2me | Theorems.hex_5d.hex_ff.Thm_ThreeSum_TernaryConvolution_factorial_ne_zero
-- name    : ThreeSum.TernaryConvolution.factorial_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T07:20:57.310494+00:00
-- url     : https://prove2.me/theorems/5dffacdc-3076-440b-be4e-9bdcc49b6f2b
-- title:
--   Ternary Convolution: factorial ne zero
-- statement:
--   The Ternary Convolution construction uses the factorial ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryConvolution.lean#L52-L53
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryConvolution.lean#L52-L53

import Definitions.hex_22.hex_f5.Def_Submission_ThreeSum_TernaryReconstruction
import Definitions.hex_ac.hex_01.Def_Submission_ThreeSum_TernaryTransform
import Mathlib.Algebra.BigOperators.Finprod
import Definitions.hex_8c.hex_39.Def_Submission_ThreeSum_TernaryConvolution
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryConvolution
open Finset ThreeSum.TernaryJointType ThreeSum.TernaryBank
open ThreeSum.TernaryEuler ThreeSum.TernaryQuery ThreeSum.TernaryReconstruction
set_option maxHeartbeats 2000000

theorem ThreeSum.TernaryConvolution.factorial_ne_zero {N : ℕ} (A : TritWord N) : factorial A≠0 := by sorry
