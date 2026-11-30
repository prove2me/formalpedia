-- Prove2me | Theorems.hex_c9.hex_d2.Thm_ThreeSum_LightWeightedGlobalGlobalPreludeProof_meets
-- name    : ThreeSum.LightWeightedGlobalGlobalPreludeProof.meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T14:09:39.227719+00:00
-- url     : https://prove2.me/theorems/c9d26616-e224-4296-9d6e-6bd3b46af2e8
-- title:
--   Light Weighted Global Global Prelude Proof: meets
-- statement:
--   The entire once-per-input prelude is physically executed from [n,free].
--   Dimensions and the field menu are computed, never passed as input advice.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryGlobalPreludeProof.lean#L86-L278
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryGlobalPreludeProof.lean#L86-L278

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_f2.hex_74.Def_Submission_Weighted_Global_LightTernaryGlobalPrelude
import Definitions.hex_03.hex_92.Def_Submission_Weighted_Global_LightTernaryGlobalPreludeProof
import Theorems.hex_32.hex_62.Thm_ThreeSum_LightArgumentTable_meets
import Definitions.hex_1a.hex_d1.Def_WeightedCache3SUM_Alias_d9563e39a04084e5
import Definitions.hex_92.hex_3d.Def_WeightedCache3SUM_Alias_d7235e9f603abd3f
import Theorems.hex_73.hex_14.Thm_ThreeSum_LightCacheEnumeration_meets
import Theorems.hex_20.hex_ef.Thm_ThreeSum_LightCoefficientDecode_meets
import Theorems.hex_a6.hex_7f.Thm_ThreeSum_LightExtensionFactorCheck_Procs_meets
import Theorems.hex_39.hex_b4.Thm_ThreeSum_LightExtensionFactorPredicate_Procs_meets
import Theorems.hex_0e.hex_7a.Thm_ThreeSum_LightExtensionMultiplyCell_meets
import Theorems.hex_1b.hex_07.Thm_ThreeSum_LightExtensionMultiplyTable_meets
import Theorems.hex_cb.hex_0e.Thm_ThreeSum_LightExtensionQuotientPredicate_Procs_meets
import Theorems.hex_3c.hex_c7.Thm_ThreeSum_LightExtensionSeedMatrix_meets
import Theorems.hex_ca.hex_70.Thm_ThreeSum_LightExtensionSeedRow_meets
import Theorems.hex_1e.hex_4d.Thm_ThreeSum_LightFiniteTable_meets
import Definitions.hex_a4.hex_0e.Def_WeightedCache3SUM_Alias_3252ff1ef14149f2
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_4e.hex_be.Def_WeightedCache3SUM_Alias_d92129e9a4741fac
import Theorems.hex_c3.hex_a9.Thm_ThreeSum_LightNaturalDot_meets
import Definitions.hex_2c.hex_eb.Def_WeightedCache3SUM_Alias_54f2bf19dfb01d66
import Definitions.hex_db.hex_4d.Def_WeightedCache3SUM_Alias_9a4576158068ee52
import Theorems.hex_1c.hex_4d.Thm_ThreeSum_LightPairSearch_meets
import Theorems.hex_b1.hex_11.Thm_ThreeSum_LightPolynomialCoefficient_meets
import Theorems.hex_c0.hex_16.Thm_ThreeSum_LightPolynomialProductArray_meets
import Theorems.hex_36.hex_5d.Thm_ThreeSum_LightPolynomialProductCheck_meets
import Theorems.hex_f7.hex_c9.Thm_ThreeSum_LightPolynomialQuotientCheck_Procs_meets
import Theorems.hex_23.hex_5f.Thm_ThreeSum_LightPrimeAddArray_meets
import Definitions.hex_fc.hex_ce.Def_WeightedCache3SUM_Alias_e6a24ed55341e959
import Theorems.hex_52.hex_ea.Thm_ThreeSum_LightScales_Procs_meets
import Definitions.hex_e5.hex_64.Def_WeightedCache3SUM_Alias_984013d7ba738e5d
import Theorems.hex_82.hex_9d.Thm_ThreeSum_LightSignedCoefficientLayout_meets
import Theorems.hex_31.hex_c9.Thm_ThreeSum_LightSignedCoefficientMatrix_meets
import Definitions.hex_04.hex_19.Def_WeightedCache3SUM_Alias_73246870e6a638ab
import Definitions.hex_9f.hex_e6.Def_WeightedCache3SUM_Alias_098d503c7eb426c7
import Theorems.hex_00.hex_2d.Thm_ThreeSum_LightTernaryDivide_meets
import Theorems.hex_46.hex_ea.Thm_ThreeSum_LightTernaryEnumeration_meets
import Theorems.hex_ac.hex_2a.Thm_ThreeSum_LightTernaryEulerMemo_meets
import Theorems.hex_87.hex_cd.Thm_ThreeSum_LightTernaryEulerRow_meets
import Theorems.hex_09.hex_6f.Thm_ThreeSum_LightTernaryEulerScan_meets
import Theorems.hex_71.hex_a4.Thm_ThreeSum_LightTernaryInversePass_meets
import Theorems.hex_44.hex_d4.Thm_ThreeSum_LightTernaryMetadata_meets
import Theorems.hex_42.hex_50.Thm_ThreeSum_LightTernaryPass_meets
import Theorems.hex_5a.hex_25.Thm_ThreeSum_LightTernaryProduct_meets
import Theorems.hex_ad.hex_e8.Thm_ThreeSum_LightTernaryQueryLookup_meets
import Theorems.hex_4d.hex_ff.Thm_ThreeSum_LightTernaryRankTable_meets
import Theorems.hex_bb.hex_4c.Thm_ThreeSum_LightTernaryRank_meets
import Theorems.hex_53.hex_5f.Thm_ThreeSum_LightTernaryRowSelector_meets
import Theorems.hex_ed.hex_ee.Thm_ThreeSum_LightTernarySignedRow_Procs_meets
import Theorems.hex_87.hex_36.Thm_ThreeSum_LightWeightedBankAssembly_meets
import Theorems.hex_21.hex_4f.Thm_ThreeSum_LightWeightedCost_meets
import Theorems.hex_cc.hex_b2.Thm_ThreeSum_LightWeightedEulerMetadata_meets
import Theorems.hex_02.hex_bb.Thm_ThreeSum_LightWeightedGlobalDigitLength_meets
import Theorems.hex_2e.hex_0c.Thm_ThreeSum_LightWeightedNearDigits_meets
import Theorems.hex_66.hex_2d.Thm_ThreeSum_LightWeightedNearEnumerationMain_meets
import Theorems.hex_db.hex_34.Thm_ThreeSum_LightWeightedNearSourceWords_meets
import Theorems.hex_78.hex_bd.Thm_ThreeSum_LightWeightedNearSource_meets
import Theorems.hex_e2.hex_bf.Thm_ThreeSum_LightWeightedPredecessorTable_meets
import Theorems.hex_17.hex_be.Thm_ThreeSum_LightWeightedPredecessor_meets
import Theorems.hex_64.hex_79.Thm_ThreeSum_ReportingHostRelocation_meets

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightWeightedGlobalGlobalPreludeProof
open Light LightWeightedGlobalGlobalPrelude
open LightExtensionBackendLayout hiding params
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

theorem ThreeSum.LightWeightedGlobalGlobalPreludeProof.meets {lim : Limits} {M b p K κ n free depth : ℕ} [Fact p.Prime]
    (μ : ℕ→ℤ) (hM : 1<M) (hb : 1<b) (hn : 0<n)
    (hw : (lim.space:ℤ)≤lim.word)
    (hspace : finish free (LightWeightedGlobalDimensions.dim M b p K n (n^κ)) p
      (p^(LightWeightedGlobalDimensions.dim M b p K n (n^κ))) (LightWeightedGlobalDimensions.J M b n (n^κ))≤lim.space)
    (hdepth : depth+15<lim.depth)
    (hScales : ((1000*(n+1):ℕ):ℤ)≤lim.word)
    (hDimensions : (LightWeightedGlobalDimensions.word M b p K n (n^κ):ℤ)≤lim.word)
    (hU : ((n^κ:ℕ):ℤ)≤lim.word) (hκ : (κ:ℤ)≤lim.word) :
    Meets lim (program M b p K κ) 49 depth [n,free] μ (time M b p K κ n free)
      (fun z ν=>∃c<p^(LightWeightedGlobalDimensions.dim M b p K n (n^κ)),
        z=(free:ℤ) ∧
        Irreducible (TernaryExtensionEncoding.monicOfCode (p:=p)
          (LightWeightedGlobalDimensions.dim M b p K n (n^κ)) c) ∧
        Seg ν free (header n (n^κ) (LightWeightedGlobalDimensions.r M n)
          (LightWeightedGlobalDimensions.J M b n (n^κ)) (LightWeightedGlobalDimensions.dim M b p K n (n^κ)) p
          (p^(LightWeightedGlobalDimensions.dim M b p K n (n^κ))) free c) ∧
        Seg ν (params free) (LightScales.values n) ∧
        Menu ν (backend free) (LightWeightedGlobalDimensions.dim M b p K n (n^κ)) p
          (p^(LightWeightedGlobalDimensions.dim M b p K n (n^κ))) (LightWeightedGlobalDimensions.J M b n (n^κ)) c ∧
        Kept μ ν free) := by sorry
