-- Prove2me | Theorems.hex_b1.hex_c8.Thm_ThreeSum_LightWantedSetup_time_bound
-- name    : ThreeSum.LightWantedSetup.time_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T10:16:58.860292+00:00
-- url     : https://prove2.me/theorems/b1c880b7-4c90-44a0-855d-4796ae97b8d2
-- title:
--   Light Wanted Setup: time bound
-- statement:
--   The Light Wanted Setup construction uses the time bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightWantedSetup.lean#L194-L205
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightWantedSetup.lean#L194-L205

import Definitions.hex_1e.hex_3c.Def_Submission_ThreeSum_LightWantedJoin
import Definitions.hex_05.hex_4e.Def_Submission_ThreeSum_WantedResidueKeys
import Definitions.hex_08.hex_8d.Def_Submission_ThreeSum_LightSourceBucketSetup
import Definitions.hex_65.hex_60.Def_Submission_ThreeSum_ReportingHostRelocation
import Definitions.hex_1c.hex_52.Def_Submission_ThreeSum_LightWantedSetup
import Theorems.hex_92.hex_1e.Thm_ThreeSum_LightBalancedOffset_time_bound
import Theorems.hex_22.hex_7a.Thm_ThreeSum_LightBlockCoefficients_time_bound
import Theorems.hex_1a.hex_1c.Thm_ThreeSum_LightKaratsuba_time_bound
import Theorems.hex_c0.hex_ad.Thm_ThreeSum_LightLocalKeyRow_time_bound
import Theorems.hex_fb.hex_62.Thm_ThreeSum_LightLocalKeys_time_bound
import Theorems.hex_08.hex_34.Thm_ThreeSum_LightMaskBits_time_bound
import Theorems.hex_f7.hex_16.Thm_ThreeSum_LightMaskHashes_time_bound
import Definitions.hex_1b.hex_50.Def_WeightedCache3SUM_Alias_957e2f25efb6cbcf
import Theorems.hex_15.hex_52.Thm_ThreeSum_LightResidueHistogram_time_bound
import Theorems.hex_a4.hex_5b.Thm_ThreeSum_LightSourceBucketBuild_time_bound
import Theorems.hex_e5.hex_38.Thm_ThreeSum_LightSourceBucketFromHistogram_time_bound
import Theorems.hex_cf.hex_d7.Thm_ThreeSum_LightSourceBucketSetup_time_bound
import Theorems.hex_d7.hex_65.Thm_ThreeSum_LightSourceResidues_time_bound
import Theorems.hex_53.hex_af.Thm_ThreeSum_LightWantedJoin_time_bound

set_option autoImplicit false
open ThreeSum ThreeSum.LightWantedSetup
open Light WantedResidueKeys
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {lim : Limits}

theorem ThreeSum.LightWantedSetup.time_bound (M : ℕ) (left right : ℕ → ℤ) (NL NR U D : ℕ) (shift : ℤ) :
    time M left right NL NR U D shift ≤
      2000*(NL+NR+M+total M left right NL NR shift+1)*
        (Nat.log 2 (U+1)+Nat.log 2 (M+D+1)+1) := by sorry
