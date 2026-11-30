-- Prove2me | Theorems.hex_8d.hex_64.Thm_ThreeSum_LightWeightedGlobalPrefixSetup_time_bound
-- name    : ThreeSum.LightWeightedGlobalPrefixSetup.time_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T12:51:32.979266+00:00
-- url     : https://prove2.me/theorems/8d64fc1e-0976-4f0f-addb-b3aab782f249
-- title:
--   Light Weighted Global Prefix Setup: time bound
-- statement:
--   The Light Weighted Global Prefix Setup construction uses the time bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryPrefixSetup.lean#L174-L178
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryPrefixSetup.lean#L174-L178

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_5c.hex_90.Def_Submission_Weighted_EnumerationSetup
import Definitions.hex_00.hex_1d.Def_Submission_ThreeSum_LightNatPower
import Definitions.hex_26.hex_3d.Def_Submission_Weighted_BankCanonical
import Definitions.hex_ce.hex_c4.Def_Submission_Weighted_Global_DimensionBounds
import Definitions.hex_95.hex_4c.Def_Submission_Weighted_Global_LightTernaryPrefixSetup
import Theorems.hex_07.hex_54.Thm_ThreeSum_LightCacheEnumeration_time_bound
import Theorems.hex_08.hex_34.Thm_ThreeSum_LightMaskBits_time_bound
import Theorems.hex_4f.hex_7b.Thm_ThreeSum_LightSubsetEnumeration_time_bound
import Theorems.hex_dc.hex_21.Thm_ThreeSum_LightTernaryDivide_time_bound
import Theorems.hex_d3.hex_b9.Thm_ThreeSum_LightTernaryEnumeration_time_bound
import Theorems.hex_2c.hex_14.Thm_ThreeSum_LightTernaryEulerMemo_time_bound
import Theorems.hex_68.hex_27.Thm_ThreeSum_LightTernaryEulerRow_time_bound
import Theorems.hex_53.hex_e2.Thm_ThreeSum_LightTernaryInversePass_time_bound
import Theorems.hex_2e.hex_b6.Thm_ThreeSum_LightTernaryLookup_time_bound
import Theorems.hex_92.hex_3a.Thm_ThreeSum_LightTernaryMetadata_time_bound
import Theorems.hex_2a.hex_e2.Thm_ThreeSum_LightTernaryPass_time_bound
import Theorems.hex_91.hex_a0.Thm_ThreeSum_LightTernaryQueryLookup_time_bound
import Theorems.hex_40.hex_d4.Thm_ThreeSum_LightTernaryRankTable_time_bound
import Theorems.hex_06.hex_78.Thm_ThreeSum_LightWeightedEnumerationSetup_time_bound
import Theorems.hex_0d.hex_74.Thm_ThreeSum_LightWeightedEulerMetadata_time_bound
import Theorems.hex_99.hex_e5.Thm_ThreeSum_LightWeightedNearEnumeration_time_bound
import Theorems.hex_1b.hex_a1.Thm_ThreeSum_LightWeightedNearSetup_time_bound
import Theorems.hex_3c.hex_16.Thm_ThreeSum_LightWeightedNearSource_time_bound
import Theorems.hex_81.hex_12.Thm_ThreeSum_LightWeightedPredecessorTable_time_bound
import Theorems.hex_d0.hex_d2.Thm_ThreeSum_LightWeightedPredecessor_time_bound

set_option autoImplicit false
open ThreeSum ThreeSum.LightWeightedGlobalPrefixSetup
open Light LightSubsetAddress WeightedAddresses WeightedBankEnumeration
open WeightedGlobalLocalParameters WeightedGlobalDimensionBounds
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
variable {lim : Limits} {P : Program}

theorem ThreeSum.LightWeightedGlobalPrefixSetup.time_bound (m j : ℕ) :
    time m j≤ 600*(N m j+1)*(nb m j+1)+20*j+600 := by sorry
