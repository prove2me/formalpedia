-- Prove2me | Theorems.hex_52.hex_eb.Thm_ThreeSum_LightBandEnumeration_count_mono
-- name    : ThreeSum.LightBandEnumeration.count_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:36:03.185562+00:00
-- url     : https://prove2.me/theorems/52ebf0f0-d451-4fae-aef1-a915b1dee8d0
-- title:
--   Light Band Enumeration: count mono
-- statement:
--   The Light Band Enumeration construction uses the count mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBandEnumeration.lean#L368-L372
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBandEnumeration.lean#L368-L372

import Definitions.hex_4b.hex_9a.Def_Submission_ThreeSum_LightBandTable
import Definitions.hex_64.hex_96.Def_Submission_ThreeSum_BandEnumeration
import Definitions.hex_80.hex_af.Def_Submission_ThreeSum_LightCapacity
import Definitions.hex_8a.hex_8e.Def_Submission_ThreeSum_LightBandEnumeration
set_option autoImplicit false
open ThreeSum ThreeSum.LightBandEnumeration
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
open Light ThreeSum.BandEnumeration ThreeSum.LightSubsetAddress
variable {lim : Limits} {P : Program}

theorem ThreeSum.LightBandEnumeration.count_mono {a b c a' b' c' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    count a b c ≤ count a' b' c' := by sorry
