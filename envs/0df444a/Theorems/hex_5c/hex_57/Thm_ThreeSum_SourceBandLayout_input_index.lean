-- Prove2me | Theorems.hex_5c.hex_57.Thm_ThreeSum_SourceBandLayout_input_index
-- name    : ThreeSum.SourceBandLayout.input_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T10:31:50.479009+00:00
-- url     : https://prove2.me/theorems/5c578f76-5bd6-4e8d-9f07-74d3016e6080
-- title:
--   Source Band Layout: input index
-- statement:
--   The Source Band Layout construction uses the input index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/SourceBandLayout.lean#L28-L33
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/SourceBandLayout.lean#L28-L33

import Definitions.hex_50.hex_48.Def_Submission_ThreeSum_BandPartition
import Definitions.hex_8c.hex_28.Def_Submission_ThreeSum_LightSourceBucketOriginal
import Definitions.hex_e2.hex_d9.Def_Submission_ThreeSum_SourceBucketView
import Definitions.hex_62.hex_0d.Def_Submission_ThreeSum_SourceBandLayout
set_option autoImplicit false
open ThreeSum ThreeSum.SourceBandLayout
open BandPartition LightHistogram SourceBuckets

theorem ThreeSum.SourceBandLayout.input_index {n g i j : ℕ} (hg : 0 < g) (hi : i < size n g) (hj : j < len n g i) :
    start g i+j < n := by sorry
