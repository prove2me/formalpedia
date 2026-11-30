-- Prove2me | Theorems.hex_7d.hex_62.Thm_ThreeSum_BlockIndexedQuery_rightPrefix_card
-- name    : ThreeSum.BlockIndexedQuery.rightPrefix_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:35:03.932972+00:00
-- url     : https://prove2.me/theorems/7d6207e6-ac2b-47a5-bf77-6588f50ce41f
-- title:
--   Block Indexed Query: right Prefix card
-- statement:
--   The Block Indexed Query construction uses the right Prefix card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/BlockIndexedQuery.lean#L80-L88
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/BlockIndexedQuery.lean#L80-L88

import Definitions.hex_8b.hex_80.Def_Submission_ThreeSum_BlockIndex
import Definitions.hex_e7.hex_5f.Def_Submission_ThreeSum_StoredReporting
import Definitions.hex_8b.hex_1c.Def_Submission_ThreeSum_SubsetTransport
import Definitions.hex_5f.hex_c1.Def_Submission_ThreeSum_SubsetStages
import Mathlib.Data.Fintype.Fin
import Definitions.hex_51.hex_61.Def_Submission_ThreeSum_BlockIndexedQuery
set_option autoImplicit false
open ThreeSum ThreeSum.BlockIndexedQuery
open Finset BlockRows BlockIndex BlockForced BlockEncoding GlobalEncoding
open LocalCoverBounds RawIncidences RawReporting RawPrefixCounts
open scoped BigOperators
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

theorem ThreeSum.BlockIndexedQuery.rightPrefix_card {J L h k : ℕ} (hk : k ≤ J) (Q u : Fin J → Finset (Fin L))
    (hQ : ∀ i, (Q i).card = 2*h)
    (hu : ∀ i ∈ prefixIndices J k, u i ⊆ Q i ∧ (u i).card = h) :
    (rightPrefix k Q u).card = k*h := by sorry
