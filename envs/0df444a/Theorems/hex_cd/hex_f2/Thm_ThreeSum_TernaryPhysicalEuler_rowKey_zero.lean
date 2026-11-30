-- Prove2me | Theorems.hex_cd.hex_f2.Thm_ThreeSum_TernaryPhysicalEuler_rowKey_zero
-- name    : ThreeSum.TernaryPhysicalEuler.rowKey_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:59:48.054237+00:00
-- url     : https://prove2.me/theorems/cdf20176-1b17-47ff-ab30-53e6606e8ff0
-- title:
--   Ternary Physical Euler: row Key zero
-- statement:
--   The Ternary Physical Euler construction uses the row Key zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryPhysicalEuler.lean#L70-L73
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryPhysicalEuler.lean#L70-L73

import Definitions.hex_00.hex_b3.Def_Submission_ThreeSum_LightTernaryEulerMetadata
import Definitions.hex_a3.hex_8b.Def_Submission_ThreeSum_LightTernaryEulerMemo
import Definitions.hex_9e.hex_cd.Def_Submission_ThreeSum_TernaryPartialEuler
import Definitions.hex_b3.hex_61.Def_Submission_ThreeSum_TernaryPhysicalEuler
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryPhysicalEuler
open Finset ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryEuler
open ThreeSum.TernaryCodeSemantics
set_option maxHeartbeats 3000000

theorem ThreeSum.TernaryPhysicalEuler.rowKey_zero {N nb nn T bv nv : ℕ} (R : TritWord N)
    (bankWords nearWords : ℕ → TritWord N) (i : Fin N) (hi : (R i).val=0) :
    rowKey R bankWords nearWords nb nn T bv nv i.val=bv := by sorry
