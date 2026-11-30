-- Prove2me | Theorems.hex_9b.hex_c6.Thm_ThreeSum_LightWeightedGlobalQuarticStep_meets
-- name    : ThreeSum.LightWeightedGlobalQuarticStep.meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T14:02:52.477321+00:00
-- url     : https://prove2.me/theorems/9bc68b20-21f3-4968-85dc-fe2be9f079b9
-- title:
--   Light Weighted Global Quartic Step: meets
-- statement:
--   The Light Weighted Global Quartic Step construction uses the meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryQuarticStep.lean#L20-L93
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryQuarticStep.lean#L20-L93

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_3a.hex_14.Def_Submission_Weighted_Global_LightTernaryTensorHeader
import Definitions.hex_34.hex_1d.Def_Submission_Weighted_Global_LightTernaryQuarticStep
import Theorems.hex_07.hex_9b.Thm_Light_MatAt_keep
import Theorems.hex_0a.hex_8f.Thm_Light_SegN_keep
import Theorems.hex_db.hex_8e.Thm_Light_Seg_keep
import Theorems.hex_e2.hex_a4.Thm_Light_VecAt_keep
import Definitions.hex_a9.hex_f0.Def_WeightedCache3SUM_Alias_fe1d986d2522f297
import Definitions.hex_1a.hex_d1.Def_WeightedCache3SUM_Alias_d9563e39a04084e5
import Definitions.hex_f4.hex_a7.Def_WeightedCache3SUM_Alias_9c326f345c0ba28d
import Definitions.hex_92.hex_3d.Def_WeightedCache3SUM_Alias_d7235e9f603abd3f
import Theorems.hex_73.hex_14.Thm_ThreeSum_LightCacheEnumeration_meets
import Definitions.hex_d9.hex_23.Def_WeightedCache3SUM_Alias_cd0e44d57dc54f82
import Theorems.hex_1e.hex_4d.Thm_ThreeSum_LightFiniteTable_meets
import Definitions.hex_70.hex_43.Def_WeightedCache3SUM_Alias_54cf43efc96d8adf
import Definitions.hex_cd.hex_d7.Def_WeightedCache3SUM_Alias_eb65baeba73fd57c
import Definitions.hex_36.hex_a6.Def_WeightedCache3SUM_Alias_3b3552e2795ab46d
import Definitions.hex_a4.hex_0e.Def_WeightedCache3SUM_Alias_3252ff1ef14149f2
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_e2.hex_26.Def_WeightedCache3SUM_Alias_d061ef657958844a
import Definitions.hex_b6.hex_b6.Def_WeightedCache3SUM_Alias_e1d95931a2ead3e4
import Theorems.hex_09.hex_58.Thm_ThreeSum_LightModuloCounts_Procs_meets
import Definitions.hex_a2.hex_95.Def_WeightedCache3SUM_Alias_03cdb09d18890d4e
import Definitions.hex_0e.hex_d6.Def_WeightedCache3SUM_Alias_aeb4de5e6b301b55
import Definitions.hex_62.hex_49.Def_WeightedCache3SUM_Alias_375bd97fc128be02
import Definitions.hex_2c.hex_eb.Def_WeightedCache3SUM_Alias_54f2bf19dfb01d66
import Definitions.hex_db.hex_4d.Def_WeightedCache3SUM_Alias_9a4576158068ee52
import Definitions.hex_fc.hex_ce.Def_WeightedCache3SUM_Alias_e6a24ed55341e959
import Definitions.hex_5a.hex_92.Def_WeightedCache3SUM_Alias_4b4040d8de1fb856
import Definitions.hex_f1.hex_66.Def_WeightedCache3SUM_Alias_32e47c9a32bb047b
import Theorems.hex_0f.hex_33.Thm_ThreeSum_LightReportingAffine_meets
import Definitions.hex_3f.hex_7e.Def_WeightedCache3SUM_Alias_9b3006da0fcbdf4e
import Theorems.hex_8f.hex_c2.Thm_ThreeSum_LightScaleArray_meets
import Theorems.hex_0a.hex_05.Thm_ThreeSum_LightSignedFiniteTable_meets
import Definitions.hex_04.hex_19.Def_WeightedCache3SUM_Alias_73246870e6a638ab
import Definitions.hex_43.hex_31.Def_WeightedCache3SUM_Alias_db7e3579c631dfa5
import Definitions.hex_c7.hex_4b.Def_WeightedCache3SUM_Alias_8c6e823b5fcef3e6
import Definitions.hex_14.hex_98.Def_WeightedCache3SUM_Alias_3b570d79c28763f9
import Definitions.hex_de.hex_a3.Def_WeightedCache3SUM_Alias_075817043fa4e845
import Definitions.hex_34.hex_65.Def_WeightedCache3SUM_Alias_724c353a3aa82655
import Theorems.hex_04.hex_5c.Thm_ThreeSum_LightSourceResidues_meets
import Definitions.hex_9f.hex_e6.Def_WeightedCache3SUM_Alias_098d503c7eb426c7
import Theorems.hex_00.hex_2d.Thm_ThreeSum_LightTernaryDivide_meets
import Theorems.hex_46.hex_ea.Thm_ThreeSum_LightTernaryEnumeration_meets
import Theorems.hex_ac.hex_2a.Thm_ThreeSum_LightTernaryEulerMemo_meets
import Theorems.hex_87.hex_cd.Thm_ThreeSum_LightTernaryEulerRow_meets
import Theorems.hex_09.hex_6f.Thm_ThreeSum_LightTernaryEulerScan_meets
import Theorems.hex_ce.hex_a4.Thm_ThreeSum_LightTernaryGroupedSourceKeys_meets
import Theorems.hex_f4.hex_16.Thm_ThreeSum_LightTernaryGroupedSources_meets
import Theorems.hex_71.hex_a4.Thm_ThreeSum_LightTernaryInversePass_meets
import Theorems.hex_44.hex_d4.Thm_ThreeSum_LightTernaryMetadata_meets
import Theorems.hex_8a.hex_61.Thm_ThreeSum_LightTernaryPairedPolynomial_meets
import Theorems.hex_41.hex_e1.Thm_ThreeSum_LightTernaryPairedPotentialBatch_meets
import Theorems.hex_a5.hex_74.Thm_ThreeSum_LightTernaryPairedPotential_meets
import Theorems.hex_42.hex_50.Thm_ThreeSum_LightTernaryPass_meets
import Theorems.hex_54.hex_c9.Thm_ThreeSum_LightTernaryProductChannel_meets
import Theorems.hex_5a.hex_25.Thm_ThreeSum_LightTernaryProduct_meets
import Theorems.hex_ad.hex_e8.Thm_ThreeSum_LightTernaryQueryLookup_meets
import Theorems.hex_4d.hex_ff.Thm_ThreeSum_LightTernaryRankTable_meets
import Theorems.hex_bb.hex_4c.Thm_ThreeSum_LightTernaryRank_meets
import Theorems.hex_ed.hex_ee.Thm_ThreeSum_LightTernarySignedRow_Procs_meets
import Theorems.hex_56.hex_4b.Thm_ThreeSum_LightTernarySourceHistogram_meets
import Theorems.hex_da.hex_09.Thm_ThreeSum_LightTernarySourceKeys_meets
import Theorems.hex_e6.hex_8a.Thm_ThreeSum_LightTernaryTaggedChannel_meets
import Theorems.hex_00.hex_c2.Thm_ThreeSum_LightTernaryTensorScatter_meets
import Theorems.hex_77.hex_6b.Thm_ThreeSum_LightTernaryWeightedHistogram_meets
import Definitions.hex_55.hex_b3.Def_WeightedCache3SUM_Alias_7018b9952430b957
import Definitions.hex_55.hex_91.Def_WeightedCache3SUM_Alias_5471e369d555e9e5
import Definitions.hex_14.hex_0c.Def_WeightedCache3SUM_Alias_b5410f4bcc10d599
import Theorems.hex_87.hex_36.Thm_ThreeSum_LightWeightedBankAssembly_meets
import Theorems.hex_21.hex_4f.Thm_ThreeSum_LightWeightedCost_meets
import Theorems.hex_0c.hex_b9.Thm_ThreeSum_LightWeightedCountFrontend_meets
import Theorems.hex_cc.hex_b2.Thm_ThreeSum_LightWeightedEulerMetadata_meets
import Theorems.hex_79.hex_2b.Thm_ThreeSum_LightWeightedGroupBankStep_meets
import Theorems.hex_91.hex_b1.Thm_ThreeSum_LightWeightedGroupedBanks_meets
import Theorems.hex_2e.hex_0c.Thm_ThreeSum_LightWeightedNearDigits_meets
import Theorems.hex_66.hex_2d.Thm_ThreeSum_LightWeightedNearEnumerationMain_meets
import Theorems.hex_db.hex_34.Thm_ThreeSum_LightWeightedNearSourceWords_meets
import Theorems.hex_78.hex_bd.Thm_ThreeSum_LightWeightedNearSource_meets
import Theorems.hex_e2.hex_bf.Thm_ThreeSum_LightWeightedPredecessorTable_meets
import Theorems.hex_17.hex_be.Thm_ThreeSum_LightWeightedPredecessor_meets
import Theorems.hex_ee.hex_a0.Thm_ThreeSum_LightWeightedPreparedState_Snapshot_meets
import Theorems.hex_79.hex_1e.Thm_ThreeSum_LightWeightedWantedRowDispatch_meets
import Theorems.hex_64.hex_79.Thm_ThreeSum_ReportingHostRelocation_meets

set_option autoImplicit false
open ThreeSum ThreeSum.LightWeightedGlobalQuarticStep
open Light
set_option maxHeartbeats 2400000

theorem ThreeSum.LightWeightedGlobalQuarticStep.meets {lim : Limits} {P : Program}
    {pMain pChannel pOffset pProduct pCount pScatter d : ℕ}
    (config ls nL rs nR J wL wR tensor H countOut a b c e q W keep : ℕ)
    (μ : ℕ→ℤ) (L R : ℕ→ℕ→ℤ) (counts : ℕ→ℤ) (argv : List ℤ) (hostTime : ℕ)
    (hmain : P[pMain]?=some (body pChannel pCount pScatter))
    (hChannel : P[pChannel]?=some (LightTernaryTaggedChannel.body pOffset pProduct))
    (hOffset : P[pOffset]?=some LightTernaryTaggedChannel.offsetBody)
    (hProduct : P[pProduct]?=some LightTernaryProductChannel.body)
    (hScatter : P[pScatter]?=some LightTernaryTensorScatter.body)
    (hw : (lim.space : ℤ)≤lim.word) (hd : d+1<lim.depth)
    (ha : a<J+2) (hb : b<J+2) (hc : c<J+2) (he : e<J+2) (hq : q<W) (hW : 0<W)
    (hconfig : config+106≤wL) (hconfigSpace : config+106≤lim.space)
    (hls : ls+nL*(J+2)≤wL) (hrs : rs+nR*(J+2)≤wL)
    (hweights : wL+nL≤wR) (hweightsSpace : wR+nR≤lim.space)
    (htensor : tensor+H*W≤wL) (hkeep : wL≤keep)
    (hcount : countOut+H≤lim.space) (hcountSep : tensor+H*W≤countOut)
    (hWword : (W : ℤ)≤lim.word) (hHword : (H : ℤ)≤lim.word)
    (U : ℕ) (hword : ((U : ℤ)+1)^2≤lim.word) (hindex : ((J+3 : ℕ) : ℤ)≤lim.word)
    (hL : ∀ i<nL, ∀ j<J+2, μ (ls+i*(J+2)+TernarySignedLayout.offset J j)=L i j)
    (hR : ∀ i<nR, ∀ j<J+2, μ (rs+i*(J+2)+TernarySignedLayout.offset J j)=R i j)
    (hLb : ∀ i<nL, ∀ j<J+2, |L i j|≤(U : ℤ))
    (hRb : ∀ i<nR, ∀ j<J+2, |R i j|≤(U : ℤ))
    (hlen : argv.length=106) (hargs : ∀ i<106, μ (config+i)=argv.getD i 0)
    (hHost : ∀ ν, SameOutside2 μ ν wL nL wR nR →
      (∀ i<nL, ν (wL+i)=L i a*L i b) → (∀ i<nR, ν (wR+i)=R i c*R i e) →
      Meets lim P pCount (d+1) argv ν hostTime
        (fun _ ξ => Kept ν ξ keep ∧ ∀ j<H, ξ (countOut+j)=counts j)) :
    Meets lim P pMain d
      [config,ls,nL,rs,nR,J,wL,wR,tensor,H,countOut,a,b,c,e,q,W] μ
      (LightTernaryTaggedChannel.time nL+LightTernaryTaggedChannel.time nR+
        hostTime+LightTernaryTensorScatter.time H+1500)
      (fun _ ν => (∀ j<H, ν (tensor+j*W+q)=counts j) ∧
        ∀ x<wL, (∀ j<H, x≠tensor+j*W+q) → ν x=μ x) := by sorry
