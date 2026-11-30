-- Prove2me | Theorems.hex_97.hex_2e.Thm_ThreeSum_LightSharedReportingHost_program_meets_w3sum_ac885d1
-- name    : ThreeSum.LightSharedReportingHost.program_meets_w3sum_ac885d1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T19:17:11.186384+00:00
-- url     : https://prove2.me/theorems/972ecf42-0c07-4a8d-ae05-be3dce74cf87
-- title:
--   Light Shared Reporting Host: program meets
-- statement:
--   The Light Shared Reporting Host construction uses the program meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightSharedReportingHost.lean#L74-L213
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightSharedReportingHost.lean#L74-L213

import Definitions.hex_c6.hex_69.Def_Submission_ThreeSum_LightSharedReportingBank
import Definitions.hex_64.hex_e0.Def_Submission_ThreeSum_LightSharedReportingCounts
import Definitions.hex_3a.hex_07.Def_Submission_ThreeSum_SharedReportingBankHeader
import Definitions.hex_e5.hex_d8.Def_Submission_ThreeSum_SourceControlLayout
import Definitions.hex_46.hex_09.Def_Submission_ThreeSum_LightSharedReportingHost
import Theorems.hex_f4.hex_62.Thm_ThreeSum_LightBandEnumeration_program_meets
import Theorems.hex_e2.hex_ad.Thm_ThreeSum_LightBandLookup_program_meets
import Theorems.hex_f6.hex_bf.Thm_ThreeSum_LightBandPartition_program_meets
import Theorems.hex_4f.hex_10.Thm_ThreeSum_LightBlockBoxes_program_meets
import Definitions.hex_4e.hex_b6.Def_WeightedCache3SUM_Alias_427f455cbe093cd3
import Theorems.hex_01.hex_63.Thm_ThreeSum_LightBlockChildren_program_meets
import Theorems.hex_0c.hex_34.Thm_ThreeSum_LightBlockCoefficients_program_meets
import Theorems.hex_d8.hex_d3.Thm_ThreeSum_LightBlockQuery_program_meets
import Theorems.hex_e0.hex_74.Thm_ThreeSum_LightBlockSourceHashes_program_meets
import Theorems.hex_4c.hex_1a.Thm_ThreeSum_LightBooleanDot_program_meets
import Theorems.hex_e5.hex_c9.Thm_ThreeSum_LightBoxStages_program_meets
import Theorems.hex_40.hex_c0.Thm_ThreeSum_LightBoxSum_program_meets
import Theorems.hex_5f.hex_2c.Thm_ThreeSum_LightCanonicalBoxSum_program_meets
import Theorems.hex_a3.hex_0c.Thm_ThreeSum_LightCapacity_program_meets
import Theorems.hex_b5.hex_ea.Thm_ThreeSum_LightCoverGreedy_program_meets
import Theorems.hex_3c.hex_de.Thm_ThreeSum_LightCoverScores_program_meets
import Theorems.hex_1d.hex_9a.Thm_ThreeSum_LightCoverSelect_program_meets
import Theorems.hex_7b.hex_25.Thm_ThreeSum_LightCoverUpdate_program_meets
import Theorems.hex_a3.hex_ec.Thm_ThreeSum_LightCyclic_program_meets
import Theorems.hex_99.hex_fa.Thm_ThreeSum_LightDownsetAddress_program_meets
import Theorems.hex_7e.hex_0e.Thm_ThreeSum_LightDownsetEnumerationSetup_program_meets
import Theorems.hex_28.hex_79.Thm_ThreeSum_LightDownsetEnumeration_program_meets
import Theorems.hex_4c.hex_ca.Thm_ThreeSum_LightDownsetSize_program_meets
import Theorems.hex_cf.hex_30.Thm_ThreeSum_LightExplicitSum_program_meets
import Theorems.hex_a2.hex_25.Thm_ThreeSum_LightKaratsuba_program_meets
import Theorems.hex_2b.hex_31.Thm_ThreeSum_LightLeafSum_program_meets
import Theorems.hex_a7.hex_58.Thm_ThreeSum_LightLocalCoverSchedule_program_meets
import Theorems.hex_1b.hex_b8.Thm_ThreeSum_LightLookupSum_program_meets
import Theorems.hex_71.hex_2d.Thm_ThreeSum_LightMaskBits_program_meets
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets
import Theorems.hex_25.hex_f6.Thm_ThreeSum_LightMaskHashes_program_meets
import Theorems.hex_de.hex_b7.Thm_ThreeSum_LightMaskMinimum_program_meets
import Theorems.hex_43.hex_2a.Thm_ThreeSum_LightMaskUnion_program_meets
import Theorems.hex_1a.hex_45.Thm_ThreeSum_LightModuloCounts_program_meets
import Theorems.hex_1b.hex_1e.Thm_ThreeSum_LightNormalize_program_meets
import Theorems.hex_11.hex_fd.Thm_ThreeSum_LightOneHot_program_meets
import Theorems.hex_17.hex_9e.Thm_ThreeSum_LightOutputDecodeDigits_program_meets
import Theorems.hex_03.hex_ca.Thm_ThreeSum_LightOutputDecodeDivide_program_meets
import Theorems.hex_e6.hex_aa.Thm_ThreeSum_LightPairFlags_program_meets
import Theorems.hex_aa.hex_aa.Thm_ThreeSum_LightPrimeChain_program_meets
import Theorems.hex_62.hex_fa.Thm_ThreeSum_LightPrimeMinimum_program_meets
import Theorems.hex_fa.hex_3e.Thm_ThreeSum_LightQueryBox_program_meets
import Theorems.hex_93.hex_9d.Thm_ThreeSum_LightQueryEnumeration_program_meets
import Theorems.hex_dd.hex_16.Thm_ThreeSum_LightQueryWeights_program_meets
import Theorems.hex_ef.hex_da.Thm_ThreeSum_LightRadixDigit_program_meets
import Theorems.hex_65.hex_a9.Thm_ThreeSum_LightRadixKeys_program_meets
import Theorems.hex_b7.hex_c5.Thm_ThreeSum_LightRadixRows_program_meets
import Theorems.hex_79.hex_39.Thm_ThreeSum_LightReportingAffine_program_meets
import Definitions.hex_19.hex_10.Def_WeightedCache3SUM_Alias_a2917ec7b7f9f23f
import Definitions.hex_34.hex_de.Def_WeightedCache3SUM_Alias_fc697fae61d94ff7
import Definitions.hex_c1.hex_c7.Def_WeightedCache3SUM_Alias_bb907f0b533f0452
import Definitions.hex_f3.hex_a9.Def_WeightedCache3SUM_Alias_fb2417efddae0cb5
import Definitions.hex_c0.hex_e7.Def_WeightedCache3SUM_Alias_7f1c96094f5b1c13
import Definitions.hex_10.hex_e4.Def_WeightedCache3SUM_Alias_00b35c3259394183
import Theorems.hex_5a.hex_2d.Thm_ThreeSum_LightReportingFilter_program_meets
import Definitions.hex_a2.hex_2e.Def_WeightedCache3SUM_Alias_0d2857ef7f97fcc6
import Definitions.hex_3e.hex_c7.Def_WeightedCache3SUM_Alias_781f7abf8592a079
import Theorems.hex_94.hex_66.Thm_ThreeSum_LightReportingGather_program_meets
import Theorems.hex_30.hex_1a.Thm_ThreeSum_LightReportingPackKeys_program_meets
import Definitions.hex_2d.hex_0e.Def_WeightedCache3SUM_Alias_8a2cd73670b38080
import Definitions.hex_95.hex_b9.Def_WeightedCache3SUM_Alias_bfa505cca5c6af3f
import Definitions.hex_d2.hex_cf.Def_WeightedCache3SUM_Alias_9e2aececf85d8818
import Definitions.hex_98.hex_a1.Def_WeightedCache3SUM_Alias_f4a3749c14d0f5f9
import Definitions.hex_b3.hex_e1.Def_WeightedCache3SUM_Alias_a2387e9e7b890e99
import Definitions.hex_58.hex_92.Def_WeightedCache3SUM_Alias_a02564c7d1f1443e
import Theorems.hex_9d.hex_f2.Thm_ThreeSum_LightReportingSuffixBoxes_program_meets
import Definitions.hex_95.hex_9f.Def_WeightedCache3SUM_Alias_1d08961f6f3268cd
import Definitions.hex_75.hex_47.Def_WeightedCache3SUM_Alias_b15542bf609bcf98
import Definitions.hex_4d.hex_6a.Def_WeightedCache3SUM_Alias_362a3b2d8940306a
import Definitions.hex_f0.hex_1b.Def_WeightedCache3SUM_Alias_40e937d67ef507b4
import Definitions.hex_9a.hex_d5.Def_WeightedCache3SUM_Alias_dfc7d85d435022ae
import Definitions.hex_29.hex_38.Def_WeightedCache3SUM_Alias_c19df7a51d8d0351
import Theorems.hex_0e.hex_35.Thm_ThreeSum_LightResidueHistogram_program_meets
import Theorems.hex_fa.hex_7e.Thm_ThreeSum_LightScaleArray_program_meets
import Definitions.hex_3b.hex_c6.Def_WeightedCache3SUM_Alias_8ca76b63767f07d5
import Definitions.hex_1e.hex_72.Def_WeightedCache3SUM_Alias_9ec307913a0c2e1a
import Definitions.hex_ed.hex_74.Def_WeightedCache3SUM_Alias_446a36f9920b9ea7
import Definitions.hex_16.hex_56.Def_WeightedCache3SUM_Alias_70e2e63cbf342643
import Definitions.hex_38.hex_72.Def_WeightedCache3SUM_Alias_805a48d522fdb6f4
import Definitions.hex_51.hex_37.Def_WeightedCache3SUM_Alias_8564fa03cd3297d3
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
import Theorems.hex_81.hex_93.Thm_ThreeSum_LightSwitchDepth_program_meets
import Theorems.hex_48.hex_87.Thm_ThreeSum_LightSwitch_program_meets
import Theorems.hex_72.hex_49.Thm_ThreeSum_LightWeightDecode_program_meets
import Theorems.hex_73.hex_07.Thm_ThreeSum_LightWeightRow_program_meets
import Theorems.hex_b2.hex_27.Thm_ThreeSum_LightWeightedEnumeration_program_meets
import Theorems.hex_33.hex_3b.Thm_ThreeSum_LightWeightedScore_program_meets
import Theorems.hex_bf.hex_60.Thm_ThreeSum_LightZetaCell_program_meets
import Theorems.hex_0f.hex_9f.Thm_ThreeSum_LightZetaPass_program_meets
import Theorems.hex_9c.hex_d3.Thm_ThreeSum_LightZetaStages_program_meets
import Theorems.hex_ad.hex_3d.Thm_ThreeSum_ReportingHostPairSegments_program_meets

set_option autoImplicit false
open ThreeSum ThreeSum.LightSharedReportingHost
open Light GlobalEncoding SharedReportingBankLayout SharedReportingBankRows
open SharedReportingBankHeader
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000

theorem ThreeSum.LightSharedReportingHost.program_meets_w3sum_ac885d1 {lim : Limits} {μ : ℕ → ℤ} {fB fC : ℕ → ℤ}
    {controls pairHeader bankHeader free NB NC g h J occ p m d : ℕ} {shift : ℤ}
    (Hcontrol : Seg μ controls (SourceControlLayout.values h J (2*h*J)))
    (Hpair : SourceBandPairData.Stored μ fB fC pairHeader NB NC g p m shift)
    (Hbank : SourceBandBankData.Stored μ fB fC bankHeader NB NC g h J (2*h*J) occ (p : ℤ) shift)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hcontrol : controls+3 ≤ free) (hpair : pairHeader+8 ≤ free)
    (hocc : occ+LightBlockSourceCatalog.count h J*J ≤ bankHeader)
    (hsource : SourceBandBankData.finish bankHeader NB NC g h J (2*h*J) ≤ free)
    (R : Resources lim free h J NB NC g d) :
    Meets lim program 74 d [h,J,controls,pairHeader,bankHeader,free] μ (time h J NB NC g)
      (fun result ν => result=(finish free h J NB NC g : ℤ) ∧
        Stored ν free h J NB NC g fB fC (p : ℤ) shift ∧ Kept μ ν free) := by sorry
