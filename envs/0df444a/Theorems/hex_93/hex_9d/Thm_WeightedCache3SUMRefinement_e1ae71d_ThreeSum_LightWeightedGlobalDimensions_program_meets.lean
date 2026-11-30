-- Prove2me | Theorems.hex_93.hex_9d.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalDimensions_program_meets
-- name    : WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalDimensions.program_meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T11:51:48.671808+00:00
-- url     : https://prove2.me/theorems/939d152d-31a2-4d68-bcec-8f4a20b07aaa
-- title:
--   program_meets
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/LightTernaryDimensions.lean#L50-L130
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/LightTernaryDimensions.lean#L50-L130

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_5a.hex_4d.Def_Submission_ThreeSum_LightArray
import Definitions.hex_6a.hex_96.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernaryDigitLength
import Definitions.hex_00.hex_1d.Def_Submission_ThreeSum_LightNatPower
import Definitions.hex_bf.hex_ba.Def_Submission_ThreeSum_TernaryExtensionCandidates
import Definitions.hex_7f.hex_fb.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernaryDimensions
import Theorems.hex_e2.hex_ad.Thm_ThreeSum_LightBandLookup_program_meets
import Theorems.hex_1b.hex_b8.Thm_ThreeSum_LightLookupSum_program_meets
import Theorems.hex_71.hex_2d.Thm_ThreeSum_LightMaskBits_program_meets
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets
import Theorems.hex_66.hex_60.Thm_ThreeSum_LightNatPower_program_meets
import Theorems.hex_03.hex_ca.Thm_ThreeSum_LightOutputDecodeDivide_program_meets
import Theorems.hex_7d.hex_72.Thm_ThreeSum_LightSubsetEnumeration_program_meets
import Theorems.hex_7c.hex_98.Thm_ThreeSum_LightTernaryEnumeration_program_meets
import Theorems.hex_db.hex_3d.Thm_ThreeSum_LightTernaryRank_program_meets
import Theorems.hex_27.hex_12.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightCacheEnumeration_program_meets
import Theorems.hex_c0.hex_f1.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedCost_program_meets
import Theorems.hex_f3.hex_04.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalDigitLength_program_meets
import Theorems.hex_0b.hex_57.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearEnumerationMain_program_meets

set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalDimensions
open Light WeightedGlobalSignedPadding TernaryExtensionEncoding
set_option maxHeartbeats 3000000
variable {lim : Limits} {depth : ℕ}

theorem WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalDimensions.program_meets {M b p K n U dst : ℕ} [Fact p.Prime]
    (μ : ℕ → ℤ) (hM : 1<M) (hb : 1<b) (hn : 0<n)
    (hw : (lim.space : ℤ)≤lim.word) (hspace : dst+4≤lim.space)
    (hdepth : depth+1<lim.depth) (hword : (word M b p K n U : ℤ)≤lim.word) :
    Meets lim (program M b p K) 0 depth [n,U,dst] μ (time M b p K n U)
      (fun z ν => z=((p^(dim M b p K n U) : ℕ) : ℤ) ∧
        Seg ν dst [(r M n : ℤ),J M b n U,dim M b p K n U,(p^(dim M b p K n U) : ℕ)] ∧
        Kept μ ν dst) := by sorry
