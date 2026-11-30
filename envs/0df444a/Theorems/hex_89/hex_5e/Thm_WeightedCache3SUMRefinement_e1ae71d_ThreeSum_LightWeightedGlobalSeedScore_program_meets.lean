-- Prove2me | Theorems.hex_89.hex_5e.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalSeedScore_program_meets
-- name    : WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalSeedScore.program_meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T12:21:27.211835+00:00
-- url     : https://prove2.me/theorems/895e6ffb-41e9-4191-bf83-4fdcfbb02819
-- title:
--   program_meets
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/LightTernarySeedScore.lean#L197-L291
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/LightTernarySeedScore.lean#L197-L291

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_37.hex_d0.Def_Submission_ThreeSum_LightStoredSpan
import Definitions.hex_32.hex_d4.Def_Submission_ThreeSum_LightTernaryAppendKeys
import Definitions.hex_b5.hex_59.Def_Submission_ThreeSum_LightTernaryWantedBatch
import Definitions.hex_e7.hex_d6.Def_Submission_ThreeSum_LightOriginalCollisionScore
import Definitions.hex_b4.hex_55.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernaryTensorDriver
import Definitions.hex_f3.hex_bc.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernarySeedScore
import Theorems.hex_c5.hex_33.Thm_Light_LocalsBut_update
import Theorems.hex_16.hex_78.Thm_ThreeSum_LightBalancedOffset_program_meets
import Theorems.hex_e2.hex_ad.Thm_ThreeSum_LightBandLookup_program_meets
import Theorems.hex_0c.hex_34.Thm_ThreeSum_LightBlockCoefficients_program_meets
import Theorems.hex_4c.hex_1a.Thm_ThreeSum_LightBooleanDot_program_meets
import Theorems.hex_a3.hex_0c.Thm_ThreeSum_LightCapacity_program_meets
import Theorems.hex_a3.hex_ec.Thm_ThreeSum_LightCyclic_program_meets
import Theorems.hex_c7.hex_66.Thm_ThreeSum_LightFiniteTable_program_meets
import Theorems.hex_c5.hex_89.Thm_ThreeSum_LightFixedRadixDictionary_program_meets
import Theorems.hex_a2.hex_25.Thm_ThreeSum_LightKaratsuba_program_meets
import Theorems.hex_1b.hex_b8.Thm_ThreeSum_LightLookupSum_program_meets
import Theorems.hex_71.hex_2d.Thm_ThreeSum_LightMaskBits_program_meets
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets
import Theorems.hex_25.hex_f6.Thm_ThreeSum_LightMaskHashes_program_meets
import Theorems.hex_1a.hex_45.Thm_ThreeSum_LightModuloCounts_program_meets
import Theorems.hex_11.hex_fd.Thm_ThreeSum_LightOneHot_program_meets
import Theorems.hex_6b.hex_e2.Thm_ThreeSum_LightOriginalOffset_program_meets
import Theorems.hex_17.hex_9e.Thm_ThreeSum_LightOutputDecodeDigits_program_meets
import Theorems.hex_03.hex_ca.Thm_ThreeSum_LightOutputDecodeDivide_program_meets
import Theorems.hex_ef.hex_da.Thm_ThreeSum_LightRadixDigit_program_meets
import Theorems.hex_65.hex_a9.Thm_ThreeSum_LightRadixKeys_program_meets
import Theorems.hex_b7.hex_c5.Thm_ThreeSum_LightRadixRows_program_meets
import Theorems.hex_79.hex_39.Thm_ThreeSum_LightReportingAffine_program_meets
import Theorems.hex_0e.hex_35.Thm_ThreeSum_LightResidueHistogram_program_meets
import Theorems.hex_fa.hex_7e.Thm_ThreeSum_LightScaleArray_program_meets
import Theorems.hex_bc.hex_a7.Thm_ThreeSum_LightSignedFiniteTable_program_meets
import Theorems.hex_7f.hex_c0.Thm_ThreeSum_LightSmallDivide_program_meets
import Theorems.hex_d1.hex_31.Thm_ThreeSum_LightSourceResidues_program_meets
import Theorems.hex_7d.hex_72.Thm_ThreeSum_LightSubsetEnumeration_program_meets
import Theorems.hex_7c.hex_98.Thm_ThreeSum_LightTernaryEnumeration_program_meets
import Theorems.hex_d1.hex_02.Thm_ThreeSum_LightTernaryOriginalJoin_program_meets
import Theorems.hex_56.hex_bf.Thm_ThreeSum_LightTernaryParallelDictionaries_program_meets
import Theorems.hex_db.hex_3d.Thm_ThreeSum_LightTernaryRank_program_meets
import Theorems.hex_8b.hex_03.Thm_ThreeSum_LightTernarySourceHost_program_meets
import Theorems.hex_55.hex_a2.Thm_ThreeSum_LightTernaryWantedBatch_program_meets
import Theorems.hex_90.hex_0d.Thm_ThreeSum_LightTernaryWantedCanonical_program_meets
import Theorems.hex_1b.hex_9c.Thm_ThreeSum_LightWantedJoin_program_meets
import Definitions.hex_e3.hex_c7.Def_WeightedCache3SUM_Alias_631140e497667d8d
import Theorems.hex_73.hex_07.Thm_ThreeSum_LightWeightRow_program_meets
import Theorems.hex_27.hex_12.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightCacheEnumeration_program_meets
import Theorems.hex_c0.hex_f1.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedCost_program_meets
import Theorems.hex_0b.hex_57.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearEnumerationMain_program_meets
import Theorems.hex_0c.hex_bc.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedSourceCountHost_Reads_update
import Theorems.hex_48.hex_9f.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedSourceCountHost_program_meets

set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalSeedScore
open Light
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalSeedScore.program_meets {lim : Limits}
    {menu seed J catalog catalogRows p power Bmatrix Bold Bnew nB Cmatrix Cold Cnew nC
      Omatrix Oold Onew nO positions wanted work hashWork hist header leftTagged rightTagged
      leftWeights rightWeights tensor countOutput quadScratch quadPowers potentialColumns
      potentialPowers flags scoreB scoreC scorePaired prefixLength R S K d
      TS TB TC TO TW TD XB XC TP H : ℕ}
    (raws : List ℤ) (words maps : List ℕ) (xl yl zl xr yr zr : List ℤ)
    (μ : ℕ → ℤ) (flag collisionB collisionC paired : ℤ)
    (PB PC PO PW PX PY PZ : (ℕ → ℤ) → Prop)
    (hw : (lim.space : ℤ)≤lim.word) (hLen : J+2≤lim.space)
    (hRow : menu+seed*(J+2)≤lim.space)
    (hMod : power*p≤lim.space) (hHeader : header+104<lim.space)
    (hWanted : wanted+3*H≤lim.space) (hDivWord : ((3*H+5 : ℕ) : ℤ)≤lim.word)
    (hFlagAddr : flags+seed<lim.space) (hBAddr : scoreB+seed<lim.space)
    (hCAddr : scoreC+seed<lim.space) (hPAddr : scorePaired+seed<lim.space)
    (hFlagWord : |flag|≤lim.word) (hBWord : |collisionB|≤lim.word)
    (hCWord : |collisionC|≤lim.word) (hPWord : |paired|≤lim.word)
    (hd : d<lim.depth) (hTD : LightSmallDivide.time (3*H) 3≤TD)
    (hSpan : Meets lim LightStoredSpan.program 6 (d+1)
      [catalog,catalogRows,J,menu+seed*(J+2)] μ TS (fun r ν => r=flag ∧ ν=μ))
    (hB : Meets lim LightTernaryAppendKeys.program 6 (d+1)
      [Bmatrix,menu+seed*(J+2),Bold,Bnew,nB,J+2,p,power,hashWork] μ TB (fun _ ν => PB ν))
    (hC : ∀ ν, PB ν → Meets lim LightTernaryAppendKeys.program 6 (d+1)
      [Cmatrix,menu+seed*(J+2),Cold,Cnew,nC,J+2,p,power,hashWork] ν TC (fun _ ξ => PC ξ))
    (hO : ∀ ν, PC ν → Meets lim LightTernaryAppendKeys.program 6 (d+1)
      [Omatrix,menu+seed*(J+2),Oold,Onew,nO,J+2,p,power,hashWork] ν TO (fun _ ξ => PO ξ))
    (hW : ∀ ν, PO ν → Meets lim (LightTernaryWantedBatch.program p R S raws words maps) 4 (d+1)
      [prefixLength,Onew,positions,nO,wanted,work] ν TW
      (fun r ξ => r=((wanted+3*H : ℕ) : ℤ) ∧ PW ξ))
    (hXB : ∀ ν, PW ν → Meets lim LightOriginalCollisionScore.program 0 (d+1)
      [Bnew,nB,hist,power*p] ν XB (fun r ξ => r=collisionB ∧ PX ξ))
    (hXC : ∀ ν, PX ν → Meets lim LightOriginalCollisionScore.program 0 (d+1)
      [Cnew,nC,hist,power*p] ν XC (fun r ξ => r=collisionC ∧ PY ξ))
    (hTensor : ∀ ν, PY ν →
      Meets lim (LightWeightedGlobalTensorDriver.program xl yl zl xr yr zr K) LightWeightedGlobalTensorDriver.entry (d+1)
        [header,leftTagged,nB,rightTagged,nC,J,leftWeights,rightWeights,tensor,H,countOutput,
          quadScratch,quadPowers,potentialColumns,potentialPowers]
        (Function.update ν (header+104) (H : ℤ)) TP (fun r ξ => r=paired ∧ PZ ξ)) :
    Meets lim (program p R S K raws words maps xl yl zl xr yr zr) 176 d
      (args menu seed J catalog catalogRows p power Bmatrix Bold Bnew nB Cmatrix Cold Cnew nC
        Omatrix Oold Onew nO positions wanted work hashWork hist header leftTagged rightTagged
        leftWeights rightWeights tensor countOutput quadScratch quadPowers potentialColumns
        potentialPowers flags scoreB scoreC scorePaired prefixLength) μ
      (time TS TB TC TO TW TD XB XC TP)
      (fun r ν => r=flag ∧ ∃ ξ, PZ ξ ∧ ν=
        Function.update (Function.update (Function.update (Function.update ξ
          (flags+seed) flag) (scoreB+seed) collisionB) (scoreC+seed) collisionC)
          (scorePaired+seed) paired) := by sorry
