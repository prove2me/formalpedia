-- Prove2me | Theorems.hex_85.hex_fb.Thm_ThreeSum_SourceBandLayout_offset_congr
-- name    : ThreeSum.SourceBandLayout.offset_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T09:05:30.179263+00:00
-- url     : https://prove2.me/theorems/85fb7a26-069f-4b8c-8ccf-164b5e57b0b8
-- title:
--   Source Band Layout: offset congr
-- statement:
--   The Source Band Layout construction uses the offset congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/SourceBandLayout.lean#L94-L100
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/SourceBandLayout.lean#L94-L100

import Definitions.hex_50.hex_48.Def_Submission_ThreeSum_BandPartition
import Definitions.hex_8c.hex_28.Def_Submission_ThreeSum_LightSourceBucketOriginal
import Definitions.hex_e2.hex_d9.Def_Submission_ThreeSum_SourceBucketView
import Definitions.hex_62.hex_0d.Def_Submission_ThreeSum_SourceBandLayout
set_option autoImplicit false
open ThreeSum ThreeSum.SourceBandLayout
open BandPartition LightHistogram SourceBuckets

theorem ThreeSum.SourceBandLayout.offset_congr {key key' : ℕ → ℕ} {N : ℕ}
    (he : ∀ i < N, key i=key' i) (r : ℕ) :
    SourceBuckets.offset key N r=SourceBuckets.offset key' N r := by sorry
