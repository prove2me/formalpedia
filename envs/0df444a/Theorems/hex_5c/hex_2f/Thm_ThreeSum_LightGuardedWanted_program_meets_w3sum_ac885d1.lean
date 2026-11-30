-- Prove2me | Theorems.hex_5c.hex_2f.Thm_ThreeSum_LightGuardedWanted_program_meets_w3sum_ac885d1
-- name    : ThreeSum.LightGuardedWanted.program_meets_w3sum_ac885d1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T14:26:02.565755+00:00
-- url     : https://prove2.me/theorems/5c2f3cb2-5141-4e02-b7c4-36955f5a6c2c
-- title:
--   Light Guarded Wanted: program meets
-- statement:
--   The Light Guarded Wanted construction uses the program meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightGuardedWanted.lean#L91-L174
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightGuardedWanted.lean#L91-L174

import Definitions.hex_67.hex_7b.Def_Submission_ThreeSum_LightCoverKeyData
import Definitions.hex_b4.hex_71.Def_Submission_ThreeSum_LightRawAKeys
import Definitions.hex_f4.hex_a0.Def_Submission_ThreeSum_LightBalancedWanted
import Definitions.hex_15.hex_24.Def_Submission_ThreeSum_LightGuardedWanted
import Theorems.hex_16.hex_78.Thm_ThreeSum_LightBalancedOffset_program_meets
import Definitions.hex_3f.hex_49.Def_WeightedCache3SUM_Alias_f4d14ad9782635c8
import Theorems.hex_0c.hex_34.Thm_ThreeSum_LightBlockCoefficients_program_meets
import Theorems.hex_4c.hex_1a.Thm_ThreeSum_LightBooleanDot_program_meets
import Theorems.hex_a3.hex_0c.Thm_ThreeSum_LightCapacity_program_meets
import Theorems.hex_b5.hex_ea.Thm_ThreeSum_LightCoverGreedy_program_meets
import Theorems.hex_16.hex_c5.Thm_ThreeSum_LightCoverKeyData_program_meets
import Theorems.hex_3c.hex_de.Thm_ThreeSum_LightCoverScores_program_meets
import Theorems.hex_1d.hex_9a.Thm_ThreeSum_LightCoverSelect_program_meets
import Theorems.hex_7b.hex_25.Thm_ThreeSum_LightCoverUpdate_program_meets
import Theorems.hex_a3.hex_ec.Thm_ThreeSum_LightCyclic_program_meets
import Theorems.hex_a2.hex_25.Thm_ThreeSum_LightKaratsuba_program_meets
import Theorems.hex_8d.hex_87.Thm_ThreeSum_LightLocalCounts_program_meets
import Theorems.hex_a7.hex_58.Thm_ThreeSum_LightLocalCoverSchedule_program_meets
import Theorems.hex_43.hex_d8.Thm_ThreeSum_LightLocalParameters_program_meets
import Theorems.hex_1b.hex_b8.Thm_ThreeSum_LightLookupSum_program_meets
import Theorems.hex_71.hex_2d.Thm_ThreeSum_LightMaskBits_program_meets
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets
import Theorems.hex_25.hex_f6.Thm_ThreeSum_LightMaskHashes_program_meets
import Theorems.hex_1a.hex_45.Thm_ThreeSum_LightModuloCounts_program_meets
import Theorems.hex_66.hex_60.Thm_ThreeSum_LightNatPower_program_meets
import Theorems.hex_11.hex_fd.Thm_ThreeSum_LightOneHot_program_meets
import Theorems.hex_6b.hex_e2.Thm_ThreeSum_LightOriginalOffset_program_meets
import Theorems.hex_e6.hex_aa.Thm_ThreeSum_LightPairFlags_program_meets
import Theorems.hex_bc.hex_78.Thm_ThreeSum_LightPrimality_program_meets
import Theorems.hex_d9.hex_17.Thm_ThreeSum_LightPrimePool_program_meets
import Theorems.hex_ef.hex_da.Thm_ThreeSum_LightRadixDigit_program_meets
import Theorems.hex_65.hex_a9.Thm_ThreeSum_LightRadixKeys_program_meets
import Theorems.hex_b7.hex_c5.Thm_ThreeSum_LightRadixRows_program_meets
import Theorems.hex_86.hex_2b.Thm_ThreeSum_LightRawAKeys_program_meets
import Theorems.hex_79.hex_39.Thm_ThreeSum_LightReportingAffine_program_meets
import Theorems.hex_0e.hex_35.Thm_ThreeSum_LightResidueHistogram_program_meets
import Theorems.hex_fa.hex_7e.Thm_ThreeSum_LightScaleArray_program_meets
import Theorems.hex_de.hex_9e.Thm_ThreeSum_LightSelectedPrime_program_meets
import Theorems.hex_7f.hex_c0.Thm_ThreeSum_LightSmallDivide_program_meets
import Theorems.hex_d1.hex_31.Thm_ThreeSum_LightSourceResidues_program_meets
import Theorems.hex_e6.hex_79.Thm_ThreeSum_LightSubsetEnumerationSetup_program_meets
import Theorems.hex_7d.hex_72.Thm_ThreeSum_LightSubsetEnumeration_program_meets
import Theorems.hex_da.hex_b9.Thm_ThreeSum_LightSubsetSetup_program_meets
import Theorems.hex_1b.hex_9c.Thm_ThreeSum_LightWantedJoin_program_meets
import Definitions.hex_e3.hex_c7.Def_WeightedCache3SUM_Alias_631140e497667d8d
import Theorems.hex_72.hex_49.Thm_ThreeSum_LightWeightDecode_program_meets
import Theorems.hex_73.hex_07.Thm_ThreeSum_LightWeightRow_program_meets

set_option autoImplicit false
open ThreeSum ThreeSum.LightGuardedWanted
open Light GlobalEncoding GlobalKeyEnumeration LocalCoverBounds
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {lim : Limits}

theorem ThreeSum.LightGuardedWanted.program_meets_w3sum_ac885d1 {μ : ℕ → ℤ} {a free P M h J U d : ℕ} [NeZero M] (xs : List ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hP : 0 < P) (ha : a+xs.length ≤ free)
    (hspace : space free P M h J U xs ≤ lim.space)
    (hword : (word P M h J U xs.length : ℤ) ≤ lim.word)
    (hd : d+512*h+J+Nat.clog 2 M+3*xs.length+12 ≤ lim.depth)
    (hread : Seg μ a xs) (hvalues : ∀ x ∈ xs, |x| ≤ (U : ℤ)) :
    Meets lim program 98 d [h,J,a,xs.length,P,M,free] μ (time P M h J U xs)
      (fun r ν => r=(wantedFree free h J xs.length : ℤ) ∧
        LightWantedSetup.Output ν (wantedFree free h J xs.length) M (left P xs) (right h J)
          (3*xs.length) (totalKeys h J) (RawAKeyLists.selected M P xs h J) ∧
        M*(ν (wantedFree free h J xs.length)).toNat ≤ 3*xs.length*totalKeys h J ∧
        LightCoverKeyData.Stored ν free h J ∧
        Seg ν (LightCoverKeyData.keyEnd free h J) (RawAKeyLists.keys P xs) ∧ Kept μ ν free) := by sorry
