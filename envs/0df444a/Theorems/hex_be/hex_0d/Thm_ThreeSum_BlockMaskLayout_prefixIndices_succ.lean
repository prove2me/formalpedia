-- Prove2me | Theorems.hex_be.hex_0d.Thm_ThreeSum_BlockMaskLayout_prefixIndices_succ
-- name    : ThreeSum.BlockMaskLayout.prefixIndices_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T10:18:29.138815+00:00
-- url     : https://prove2.me/theorems/be0d2241-b1bf-41b3-933e-4cf83fc03e18
-- title:
--   Block Mask Layout: prefix Indices succ
-- statement:
--   The Block Mask Layout construction uses the prefix Indices succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/BlockMaskLayout.lean#L37-L41
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/BlockMaskLayout.lean#L37-L41

import Definitions.hex_51.hex_61.Def_Submission_ThreeSum_BlockIndexedQuery
import Definitions.hex_78.hex_c5.Def_Submission_ThreeSum_MaskDifference
import Definitions.hex_ee.hex_87.Def_Submission_ThreeSum_BlockMaskLayout
set_option autoImplicit false
open ThreeSum ThreeSum.BlockMaskLayout
open Finset BlockRows BlockIndex ThreeSum.SubsetAddress
open scoped BigOperators

theorem ThreeSum.BlockMaskLayout.prefixIndices_succ {J k : ℕ} (hk : k < J) :
    prefixIndices J (k+1) = insert ⟨k,hk⟩ (prefixIndices J k) := by sorry
