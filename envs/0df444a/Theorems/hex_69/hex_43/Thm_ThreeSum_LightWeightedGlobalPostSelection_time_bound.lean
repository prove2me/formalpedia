-- Prove2me | Theorems.hex_69.hex_43.Thm_ThreeSum_LightWeightedGlobalPostSelection_time_bound
-- name    : ThreeSum.LightWeightedGlobalPostSelection.time_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T16:17:03.475204+00:00
-- url     : https://prove2.me/theorems/6943eefc-d076-4d22-ab8d-c01f7c0ccf63
-- title:
--   Light Weighted Global Post Selection: time bound
-- statement:
--   The Light Weighted Global Post Selection construction uses the time bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryPostSelectionClosed.lean#L65-L73
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryPostSelectionClosed.lean#L65-L73

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_b3.hex_fa.Def_Submission_Weighted_Global_LightTernaryPostSelection
import Definitions.hex_9b.hex_55.Def_Submission_Weighted_Global_LightTernaryPostSelectionClosed
import Theorems.hex_92.hex_1e.Thm_ThreeSum_LightBalancedOffset_time_bound
import Theorems.hex_22.hex_7a.Thm_ThreeSum_LightBlockCoefficients_time_bound
import Theorems.hex_07.hex_54.Thm_ThreeSum_LightCacheEnumeration_time_bound
import Theorems.hex_1a.hex_1c.Thm_ThreeSum_LightKaratsuba_time_bound
import Theorems.hex_c0.hex_ad.Thm_ThreeSum_LightLocalKeyRow_time_bound
import Theorems.hex_fb.hex_62.Thm_ThreeSum_LightLocalKeys_time_bound
import Theorems.hex_08.hex_34.Thm_ThreeSum_LightMaskBits_time_bound
import Theorems.hex_f7.hex_16.Thm_ThreeSum_LightMaskHashes_time_bound
import Theorems.hex_a4.hex_ef.Thm_ThreeSum_LightOriginalCollisionCleanup_time_bound
import Definitions.hex_1b.hex_50.Def_WeightedCache3SUM_Alias_957e2f25efb6cbcf
import Theorems.hex_8c.hex_40.Thm_ThreeSum_LightOriginalSurvivorPair_time_bound
import Definitions.hex_98.hex_a5.Def_WeightedCache3SUM_Alias_a98211a6e8223f5f
import Theorems.hex_97.hex_3c.Thm_ThreeSum_LightRadixRows_time_bound
import Theorems.hex_15.hex_52.Thm_ThreeSum_LightResidueHistogram_time_bound
import Theorems.hex_a4.hex_5b.Thm_ThreeSum_LightSourceBucketBuild_time_bound
import Theorems.hex_e5.hex_38.Thm_ThreeSum_LightSourceBucketFromHistogram_time_bound
import Theorems.hex_cf.hex_d7.Thm_ThreeSum_LightSourceBucketSetup_time_bound
import Theorems.hex_d7.hex_65.Thm_ThreeSum_LightSourceResidues_time_bound
import Theorems.hex_4f.hex_7b.Thm_ThreeSum_LightSubsetEnumeration_time_bound
import Theorems.hex_79.hex_8d.Thm_ThreeSum_LightTernaryBankAssembly_time_bound
import Theorems.hex_a7.hex_96.Thm_ThreeSum_LightTernaryBankCoordinate_time_bound
import Theorems.hex_d4.hex_8a.Thm_ThreeSum_LightTernaryBankSweep_time_bound
import Theorems.hex_3d.hex_ba.Thm_ThreeSum_LightTernaryCarryCodes_time_bound
import Theorems.hex_56.hex_28.Thm_ThreeSum_LightTernaryCountFrontend_time_bound
import Theorems.hex_dc.hex_21.Thm_ThreeSum_LightTernaryDivide_time_bound
import Theorems.hex_d3.hex_b9.Thm_ThreeSum_LightTernaryEnumeration_time_bound
import Theorems.hex_2c.hex_14.Thm_ThreeSum_LightTernaryEulerMemo_time_bound
import Theorems.hex_f6.hex_5a.Thm_ThreeSum_LightTernaryEulerMetadata_time_bound
import Theorems.hex_68.hex_27.Thm_ThreeSum_LightTernaryEulerRow_time_bound
import Theorems.hex_4a.hex_eb.Thm_ThreeSum_LightTernaryGroupBankStep_time_bound
import Theorems.hex_bf.hex_d7.Thm_ThreeSum_LightTernaryGroupedBanks_time_bound
import Theorems.hex_f4.hex_7d.Thm_ThreeSum_LightTernaryGroupedSourceKeys_time_bound
import Theorems.hex_2e.hex_33.Thm_ThreeSum_LightTernaryGroupedSources_time_bound
import Theorems.hex_53.hex_e2.Thm_ThreeSum_LightTernaryInversePass_time_bound
import Theorems.hex_2e.hex_b6.Thm_ThreeSum_LightTernaryLookup_time_bound
import Theorems.hex_92.hex_3a.Thm_ThreeSum_LightTernaryMetadata_time_bound
import Theorems.hex_1e.hex_aa.Thm_ThreeSum_LightTernaryNearEnumeration_time_bound
import Theorems.hex_f0.hex_75.Thm_ThreeSum_LightTernaryNearSetup_time_bound
import Theorems.hex_c8.hex_5d.Thm_ThreeSum_LightTernaryNearSource_time_bound
import Theorems.hex_2a.hex_e2.Thm_ThreeSum_LightTernaryPass_time_bound
import Theorems.hex_a5.hex_f2.Thm_ThreeSum_LightTernaryPredecessorTable_time_bound
import Theorems.hex_b5.hex_41.Thm_ThreeSum_LightTernaryPredecessor_time_bound
import Theorems.hex_91.hex_a0.Thm_ThreeSum_LightTernaryQueryLookup_time_bound
import Theorems.hex_40.hex_d4.Thm_ThreeSum_LightTernaryRankTable_time_bound
import Theorems.hex_22.hex_0b.Thm_ThreeSum_LightTernarySignedMatrix_time_bound
import Theorems.hex_ce.hex_23.Thm_ThreeSum_LightTernarySourceHistogram_time_bound
import Theorems.hex_25.hex_d0.Thm_ThreeSum_LightTernarySourceKeys_time_bound
import Theorems.hex_0c.hex_10.Thm_ThreeSum_LightTernaryWeightedHistogram_time_bound
import Theorems.hex_53.hex_af.Thm_ThreeSum_LightWantedJoin_time_bound
import Theorems.hex_b1.hex_c8.Thm_ThreeSum_LightWantedSetup_time_bound
import Theorems.hex_71.hex_82.Thm_ThreeSum_LightWeightedBankAssembly_time_bound
import Theorems.hex_73.hex_48.Thm_ThreeSum_LightWeightedBankCoordinate_time_bound
import Theorems.hex_dc.hex_8b.Thm_ThreeSum_LightWeightedBankSweep_time_bound
import Theorems.hex_15.hex_7b.Thm_ThreeSum_LightWeightedCountFrontend_time_bound
import Theorems.hex_0d.hex_74.Thm_ThreeSum_LightWeightedEulerMetadata_time_bound
import Theorems.hex_da.hex_6d.Thm_ThreeSum_LightWeightedGroupBankStep_time_bound
import Theorems.hex_b9.hex_33.Thm_ThreeSum_LightWeightedGroupedBanks_time_bound
import Theorems.hex_99.hex_e5.Thm_ThreeSum_LightWeightedNearEnumeration_time_bound
import Theorems.hex_1b.hex_a1.Thm_ThreeSum_LightWeightedNearSetup_time_bound
import Theorems.hex_3c.hex_16.Thm_ThreeSum_LightWeightedNearSource_time_bound
import Theorems.hex_81.hex_12.Thm_ThreeSum_LightWeightedPredecessorTable_time_bound
import Theorems.hex_d0.hex_d2.Thm_ThreeSum_LightWeightedPredecessor_time_bound
import Definitions.hex_1e.hex_0b.Def_WeightedCache3SUM_Alias_f1c95625e9077016

set_option autoImplicit false
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
open ThreeSum ThreeSum.LightWeightedGlobalPostSelection
open Light TernaryMomentSchedule

theorem ThreeSum.LightWeightedGlobalPostSelection.time_bound {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (H : ℕ)
    (c : LightOriginalSurvivorPair.Layout) (keysB keysC : ℕ → ℕ) :
    time S H c keysB keysC ≤ LightWeightedGlobalMomentReporter.time S H+280*(c.nB+c.nC)+2440+
      ((TernaryOriginalCollisions.collisionPairs (fun i : Fin c.nB => keysB i.val)).card+
       (TernaryOriginalCollisions.collisionPairs (fun i : Fin c.nC => keysC i.val)).card)*
        (c.nA*(120*c.L+330)+300) := by sorry
