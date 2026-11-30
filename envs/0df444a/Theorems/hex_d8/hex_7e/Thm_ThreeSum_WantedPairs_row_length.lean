-- Prove2me | Theorems.hex_d8.hex_7e.Thm_ThreeSum_WantedPairs_row_length
-- name    : ThreeSum.WantedPairs.row_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T10:02:08.183448+00:00
-- url     : https://prove2.me/theorems/d87e1c11-0215-4eb5-966a-c613cbfe6a5c
-- title:
--   Wanted Pairs: row length
-- statement:
--   The Wanted Pairs construction uses the row length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/WantedPairs.lean#L49-L52
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/WantedPairs.lean#L49-L52

import Definitions.hex_e2.hex_d9.Def_Submission_ThreeSum_SourceBucketView
import Definitions.hex_99.hex_d2.Def_Submission_ThreeSum_RawAKeyLists
import Definitions.hex_69.hex_a7.Def_Submission_ThreeSum_LightResidues
import Definitions.hex_37.hex_9d.Def_Submission_ThreeSum_WantedPairs
set_option autoImplicit false
open ThreeSum ThreeSum.WantedPairs
open Light SourceBuckets
open scoped BigOperators
set_option maxHeartbeats 1200000

theorem ThreeSum.WantedPairs.row_length {μ : ℕ → ℤ} {offsets flat NR M i : ℕ} {left right : ℕ → ℕ}
    (H : Stored μ right NR M offsets flat) (hi : left i < M) :
    (row μ offsets flat left i).length=LightHistogram.count right (left i) NR := by sorry
