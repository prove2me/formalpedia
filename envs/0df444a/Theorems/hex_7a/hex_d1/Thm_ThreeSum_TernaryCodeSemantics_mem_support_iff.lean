-- Prove2me | Theorems.hex_7a.hex_d1.Thm_ThreeSum_TernaryCodeSemantics_mem_support_iff
-- name    : ThreeSum.TernaryCodeSemantics.mem_support_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:56:05.593111+00:00
-- url     : https://prove2.me/theorems/7ad15e5e-989f-4296-874a-4d050e88971d
-- title:
--   Ternary Code Semantics: mem support iff
-- statement:
--   The Ternary Code Semantics construction uses the mem support iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryCodeSemantics.lean#L87-L96
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryCodeSemantics.lean#L87-L96

import Definitions.hex_5c.hex_72.Def_Submission_ThreeSum_TernaryBankEnumeration
import Definitions.hex_6e.hex_64.Def_Submission_ThreeSum_LightTernaryCodes
import Definitions.hex_d6.hex_a0.Def_Submission_ThreeSum_TernaryCodeSemantics
set_option autoImplicit false
open ThreeSum ThreeSum.TernaryCodeSemantics
open Finset ThreeSum.TernaryJointType ThreeSum.TernaryAddresses
open ThreeSum.TernaryBankEnumeration ThreeSum.SubsetAddress ThreeSum.MaskErase
set_option maxHeartbeats 2000000

theorem ThreeSum.TernaryCodeSemantics.mem_support_iff {N : ℕ} (w : TritWord N) (p : Fin N × Fin 2) :
    bitPosition p ∈ support w ↔ live w p := by sorry
