-- Prove2me | Theorems.hex_6d.hex_e8.Thm_ThreeSum_LightEncodedColorNormalize_program_meets_w3sum_ac885d1
-- name    : ThreeSum.LightEncodedColorNormalize.program_meets_w3sum_ac885d1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T16:43:47.75624+00:00
-- url     : https://prove2.me/theorems/6de85de8-a9b7-4c07-9a48-d89bad28c0d0
-- title:
--   Light Encoded Color Normalize: program meets
-- statement:
--   The Light Encoded Color Normalize construction uses the program meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightEncodedColorNormalize.lean#L59-L186
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightEncodedColorNormalize.lean#L59-L186

import Definitions.hex_d0.hex_7e.Def_Submission_ThreeSum_EncodedColorNormalizedData
import Definitions.hex_46.hex_04.Def_Submission_ThreeSum_LightEncodedColorLayout
import Definitions.hex_4e.hex_58.Def_Submission_ThreeSum_LightColorParametersCosts
import Definitions.hex_20.hex_f3.Def_Submission_ThreeSum_LightEncodedColorNormalize
import Theorems.hex_16.hex_78.Thm_ThreeSum_LightBalancedOffset_program_meets
import Definitions.hex_3f.hex_49.Def_WeightedCache3SUM_Alias_f4d14ad9782635c8
import Theorems.hex_37.hex_5b.Thm_ThreeSum_LightBandCandidates_program_meets
import Theorems.hex_f4.hex_62.Thm_ThreeSum_LightBandEnumeration_program_meets
import Theorems.hex_e2.hex_ad.Thm_ThreeSum_LightBandLookup_program_meets
import Theorems.hex_f6.hex_bf.Thm_ThreeSum_LightBandPartition_program_meets
import Theorems.hex_e7.hex_70.Thm_ThreeSum_LightBandPreprocessing_program_meets
import Definitions.hex_1f.hex_9e.Def_WeightedCache3SUM_Alias_4c7c7c4548f5a674
import Theorems.hex_b4.hex_f3.Thm_ThreeSum_LightBandPrimeConstruction_program_meets
import Theorems.hex_93.hex_51.Thm_ThreeSum_LightBandPrimeDepth_program_meets
import Definitions.hex_8b.hex_39.Def_WeightedCache3SUM_Alias_7e2b05f783284e0e
import Theorems.hex_8e.hex_b2.Thm_ThreeSum_LightBandPrimeSetup_program_meets
import Theorems.hex_95.hex_e6.Thm_ThreeSum_LightBandPrimeStage_program_meets
import Theorems.hex_87.hex_1c.Thm_ThreeSum_LightBandRawACatalog_program_meets
import Theorems.hex_05.hex_ad.Thm_ThreeSum_LightBandRawAColor_program_meets
import Theorems.hex_30.hex_05.Thm_ThreeSum_LightBandRawA_program_meets
import Theorems.hex_e9.hex_66.Thm_ThreeSum_LightBandWeightedScoreSlice_program_meets
import Definitions.hex_6e.hex_6f.Def_WeightedCache3SUM_Alias_2ea73ff18fd48136
import Theorems.hex_4f.hex_10.Thm_ThreeSum_LightBlockBoxes_program_meets
import Theorems.hex_0c.hex_34.Thm_ThreeSum_LightBlockCoefficients_program_meets
import Theorems.hex_d8.hex_d3.Thm_ThreeSum_LightBlockQuery_program_meets
import Theorems.hex_e0.hex_74.Thm_ThreeSum_LightBlockSourceHashes_program_meets
import Theorems.hex_4c.hex_1a.Thm_ThreeSum_LightBooleanDot_program_meets
import Theorems.hex_e5.hex_c9.Thm_ThreeSum_LightBoxStages_program_meets
import Theorems.hex_40.hex_c0.Thm_ThreeSum_LightBoxSum_program_meets
import Theorems.hex_5f.hex_2c.Thm_ThreeSum_LightCanonicalBoxSum_program_meets
import Theorems.hex_a3.hex_0c.Thm_ThreeSum_LightCapacity_program_meets
import Theorems.hex_f4.hex_98.Thm_ThreeSum_LightClassFilter_program_meets
import Theorems.hex_09.hex_ec.Thm_ThreeSum_LightColorArray_program_meets
import Theorems.hex_44.hex_84.Thm_ThreeSum_LightColorBands_program_meets
import Theorems.hex_94.hex_eb.Thm_ThreeSum_LightColorClasses_program_meets
import Theorems.hex_47.hex_ce.Thm_ThreeSum_LightColorIndex_program_meets
import Theorems.hex_b4.hex_33.Thm_ThreeSum_LightColorParameters_program_meets
import Theorems.hex_b5.hex_ea.Thm_ThreeSum_LightCoverGreedy_program_meets
import Theorems.hex_16.hex_c5.Thm_ThreeSum_LightCoverKeyData_program_meets
import Theorems.hex_3c.hex_de.Thm_ThreeSum_LightCoverScores_program_meets
import Theorems.hex_1d.hex_9a.Thm_ThreeSum_LightCoverSelect_program_meets
import Theorems.hex_7b.hex_25.Thm_ThreeSum_LightCoverUpdate_program_meets
import Theorems.hex_a3.hex_ec.Thm_ThreeSum_LightCyclic_program_meets
import Theorems.hex_99.hex_fa.Thm_ThreeSum_LightDownsetAddress_program_meets
import Theorems.hex_7e.hex_0e.Thm_ThreeSum_LightDownsetEnumerationSetup_program_meets
import Theorems.hex_28.hex_79.Thm_ThreeSum_LightDownsetEnumeration_program_meets
import Theorems.hex_4c.hex_ca.Thm_ThreeSum_LightDownsetSize_program_meets
import Theorems.hex_7d.hex_9c.Thm_ThreeSum_LightEncodedColorLayout_program_meets
import Definitions.hex_44.hex_c2.Def_WeightedCache3SUM_Alias_5905e9e55ae598d9
import Definitions.hex_32.hex_00.Def_WeightedCache3SUM_Alias_67401caf33e47b0c
import Theorems.hex_cf.hex_30.Thm_ThreeSum_LightExplicitSum_program_meets
import Theorems.hex_66.hex_01.Thm_ThreeSum_LightGlobalSizes_program_meets
import Definitions.hex_c8.hex_a4.Def_WeightedCache3SUM_Alias_645c59421f5229aa
import Theorems.hex_ee.hex_ed.Thm_ThreeSum_LightHeaderBands_program_meets
import Theorems.hex_a2.hex_25.Thm_ThreeSum_LightKaratsuba_program_meets
import Theorems.hex_2b.hex_31.Thm_ThreeSum_LightLeafSum_program_meets
import Theorems.hex_8d.hex_87.Thm_ThreeSum_LightLocalCounts_program_meets
import Theorems.hex_a7.hex_58.Thm_ThreeSum_LightLocalCoverSchedule_program_meets
import Theorems.hex_43.hex_d8.Thm_ThreeSum_LightLocalParameters_program_meets
import Theorems.hex_1b.hex_b8.Thm_ThreeSum_LightLookupSum_program_meets
import Theorems.hex_71.hex_2d.Thm_ThreeSum_LightMaskBits_program_meets
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets
import Theorems.hex_25.hex_f6.Thm_ThreeSum_LightMaskHashes_program_meets
import Theorems.hex_de.hex_b7.Thm_ThreeSum_LightMaskMinimum_program_meets
import Theorems.hex_43.hex_2a.Thm_ThreeSum_LightMaskUnion_program_meets
import Theorems.hex_1a.hex_45.Thm_ThreeSum_LightModuloCounts_program_meets
import Theorems.hex_66.hex_60.Thm_ThreeSum_LightNatPower_program_meets
import Theorems.hex_1b.hex_1e.Thm_ThreeSum_LightNormalize_program_meets
import Theorems.hex_11.hex_fd.Thm_ThreeSum_LightOneHot_program_meets
import Theorems.hex_6b.hex_e2.Thm_ThreeSum_LightOriginalOffset_program_meets
import Theorems.hex_17.hex_9e.Thm_ThreeSum_LightOutputDecodeDigits_program_meets
import Theorems.hex_03.hex_ca.Thm_ThreeSum_LightOutputDecodeDivide_program_meets
import Theorems.hex_e6.hex_aa.Thm_ThreeSum_LightPairFlags_program_meets
import Theorems.hex_5f.hex_a1.Thm_ThreeSum_LightParameterInit_program_meets
import Theorems.hex_bc.hex_78.Thm_ThreeSum_LightPrimality_program_meets
import Theorems.hex_aa.hex_aa.Thm_ThreeSum_LightPrimeChain_program_meets
import Theorems.hex_62.hex_fa.Thm_ThreeSum_LightPrimeMinimum_program_meets
import Theorems.hex_d9.hex_17.Thm_ThreeSum_LightPrimePool_program_meets
import Theorems.hex_fa.hex_3e.Thm_ThreeSum_LightQueryBox_program_meets
import Theorems.hex_93.hex_9d.Thm_ThreeSum_LightQueryEnumeration_program_meets
import Theorems.hex_dd.hex_16.Thm_ThreeSum_LightQueryWeights_program_meets
import Theorems.hex_ef.hex_da.Thm_ThreeSum_LightRadixDigit_program_meets
import Theorems.hex_65.hex_a9.Thm_ThreeSum_LightRadixKeys_program_meets
import Theorems.hex_b7.hex_c5.Thm_ThreeSum_LightRadixRows_program_meets
import Theorems.hex_86.hex_2b.Thm_ThreeSum_LightRawAKeys_program_meets
import Theorems.hex_79.hex_39.Thm_ThreeSum_LightReportingAffine_program_meets
import Definitions.hex_c1.hex_c7.Def_WeightedCache3SUM_Alias_bb907f0b533f0452
import Definitions.hex_c0.hex_e7.Def_WeightedCache3SUM_Alias_7f1c96094f5b1c13
import Theorems.hex_30.hex_1a.Thm_ThreeSum_LightReportingPackKeys_program_meets
import Definitions.hex_2d.hex_0e.Def_WeightedCache3SUM_Alias_8a2cd73670b38080
import Definitions.hex_98.hex_a1.Def_WeightedCache3SUM_Alias_f4a3749c14d0f5f9
import Definitions.hex_b3.hex_e1.Def_WeightedCache3SUM_Alias_a2387e9e7b890e99
import Definitions.hex_58.hex_92.Def_WeightedCache3SUM_Alias_a02564c7d1f1443e
import Theorems.hex_9d.hex_f2.Thm_ThreeSum_LightReportingSuffixBoxes_program_meets
import Definitions.hex_95.hex_9f.Def_WeightedCache3SUM_Alias_1d08961f6f3268cd
import Definitions.hex_75.hex_47.Def_WeightedCache3SUM_Alias_b15542bf609bcf98
import Definitions.hex_29.hex_38.Def_WeightedCache3SUM_Alias_c19df7a51d8d0351
import Theorems.hex_0e.hex_35.Thm_ThreeSum_LightResidueHistogram_program_meets
import Theorems.hex_fa.hex_7e.Thm_ThreeSum_LightScaleArray_program_meets
import Theorems.hex_2c.hex_e4.Thm_ThreeSum_LightScales_program_meets
import Theorems.hex_de.hex_9e.Thm_ThreeSum_LightSelectedPrime_program_meets
import Theorems.hex_82.hex_8f.Thm_ThreeSum_LightSign_program_meets
import Theorems.hex_ef.hex_6a.Thm_ThreeSum_LightSignedBoxSetup_program_meets
import Theorems.hex_38.hex_99.Thm_ThreeSum_LightSignedLeafGeneral_program_meets
import Theorems.hex_de.hex_e3.Thm_ThreeSum_LightSignedLeafTable_program_meets
import Theorems.hex_26.hex_bf.Thm_ThreeSum_LightSignedLeaf_program_meets
import Theorems.hex_7f.hex_c0.Thm_ThreeSum_LightSmallDivide_program_meets
import Theorems.hex_f9.hex_b7.Thm_ThreeSum_LightSortedBands_program_meets
import Theorems.hex_42.hex_89.Thm_ThreeSum_LightSourceBuild_program_meets
import Theorems.hex_d5.hex_f1.Thm_ThreeSum_LightSourceGather_program_meets
import Theorems.hex_07.hex_18.Thm_ThreeSum_LightSourceHistogram_program_meets
import Theorems.hex_a5.hex_8b.Thm_ThreeSum_LightSourceOccurrenceArray_program_meets
import Theorems.hex_d1.hex_31.Thm_ThreeSum_LightSourceResidues_program_meets
import Theorems.hex_12.hex_1e.Thm_ThreeSum_LightSparseQuery_program_meets
import Theorems.hex_08.hex_c4.Thm_ThreeSum_LightStageLookup_program_meets
import Theorems.hex_e6.hex_79.Thm_ThreeSum_LightSubsetEnumerationSetup_program_meets
import Theorems.hex_7d.hex_72.Thm_ThreeSum_LightSubsetEnumeration_program_meets
import Theorems.hex_da.hex_b9.Thm_ThreeSum_LightSubsetSetup_program_meets
import Theorems.hex_1b.hex_9c.Thm_ThreeSum_LightWantedJoin_program_meets
import Definitions.hex_e3.hex_c7.Def_WeightedCache3SUM_Alias_631140e497667d8d
import Theorems.hex_72.hex_49.Thm_ThreeSum_LightWeightDecode_program_meets
import Theorems.hex_73.hex_07.Thm_ThreeSum_LightWeightRow_program_meets
import Theorems.hex_b2.hex_27.Thm_ThreeSum_LightWeightedEnumeration_program_meets
import Theorems.hex_33.hex_3b.Thm_ThreeSum_LightWeightedScore_program_meets
import Theorems.hex_bf.hex_60.Thm_ThreeSum_LightZetaCell_program_meets
import Theorems.hex_0f.hex_9f.Thm_ThreeSum_LightZetaPass_program_meets
import Theorems.hex_9c.hex_d3.Thm_ThreeSum_LightZetaStages_program_meets
import Theorems.hex_ad.hex_3d.Thm_ThreeSum_ReportingHostPairSegments_program_meets

set_option autoImplicit false
open ThreeSum ThreeSum.LightEncodedColorNormalize
open Light Scales BandScales ColorClassLists EncodedColorLayout EncodedColorNormalizedData
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
variable {lim : Limits} {d : ℕ}

theorem ThreeSum.LightEncodedColorNormalize.program_meets_w3sum_ac885d1 {μ : ℕ → ℤ} {src n params row free U : ℕ}
    (color : Coloring.Parameter (inputBits n+1)) (x : Fin n → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hn : 0 < n)
    (hsrc : src+n ≤ free) (hparams : params+19 ≤ free) (hrow : row+6 ≤ free)
    (hspace : space free n ≤ lim.space) (hword : (word n U : ℤ) ≤ lim.word)
    (hd : d+LightBandRawAColor.depth (inputBits n+1) n (bandSize n)+2 ≤ lim.depth)
    (hread : Seg μ src (List.ofFn x)) (hbound : ∀ i, |x i| ≤ (U : ℤ))
    (hparameters : Seg μ params (LightParameterInit.values n))
    (hcolor : Seg μ row (ColorParameters.fields color)) :
    Meets lim program 45 d [src,n,params,row,free] μ (time n)
      (fun r ν => r=(normalizedEnd free n (bandSize n) : ℤ) ∧
        EncodedColorNormalizedData.Output ν free n color x ∧ Kept μ ν free) := by sorry
