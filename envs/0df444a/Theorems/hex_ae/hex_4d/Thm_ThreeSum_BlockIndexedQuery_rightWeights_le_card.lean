-- Prove2me | Theorems.hex_ae.hex_4d.Thm_ThreeSum_BlockIndexedQuery_rightWeights_le_card
-- name    : ThreeSum.BlockIndexedQuery.rightWeights_le_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T10:13:29.823004+00:00
-- url     : https://prove2.me/theorems/ae4daec6-e5a7-4be5-be98-5bac331b22b8
-- title:
--   Block Indexed Query: right Weights le card
-- statement:
--   The Block Indexed Query construction uses the right Weights le card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/BlockIndexedQuery.lean#L142-L150
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/BlockIndexedQuery.lean#L142-L150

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
variable {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]

theorem ThreeSum.BlockIndexedQuery.rightWeights_le_card {h J : ℕ} (o : Occurrences h J) (P d : ℤ)
    (C : Finset γ) (c : γ → ℤ) (S : Finset (Coord J (512*h))) :
    rightWeights o P d C c S ≤ C.card := by sorry
