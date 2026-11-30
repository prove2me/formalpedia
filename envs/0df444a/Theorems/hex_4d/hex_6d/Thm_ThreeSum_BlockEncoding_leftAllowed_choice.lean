-- Prove2me | Theorems.hex_4d.hex_6d.Thm_ThreeSum_BlockEncoding_leftAllowed_choice
-- name    : ThreeSum.BlockEncoding.leftAllowed_choice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:54:57.035434+00:00
-- url     : https://prove2.me/theorems/4d6d3e4e-048a-4f66-9fa7-c9db72defc63
-- title:
--   Block Encoding: left Allowed choice
-- statement:
--   The Block Encoding construction uses the left Allowed choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/BlockEncoding.lean#L119-L125
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/BlockEncoding.lean#L119-L125

import Definitions.hex_d9.hex_c1.Def_Submission_ThreeSum_BlockRows
import Definitions.hex_48.hex_1b.Def_Submission_ThreeSum_RawPrefixCounts
import Definitions.hex_6f.hex_41.Def_Submission_ThreeSum_BlockEncoding
set_option autoImplicit false
open ThreeSum ThreeSum.BlockEncoding
set_option maxRecDepth 8000
open Finset
open scoped BigOperators
open GlobalEncoding LocalGraph LocalCoverBounds RawIncidences BlockRows

theorem ThreeSum.BlockEncoding.leftAllowed_choice {h J : ℕ} (t : ChoiceTuple h J) (q : GlobalOutput h J)
    (hq : tupleOutput t = q) : LeftAllowed (outputOccurrences q) (leftSubset t) := by sorry
