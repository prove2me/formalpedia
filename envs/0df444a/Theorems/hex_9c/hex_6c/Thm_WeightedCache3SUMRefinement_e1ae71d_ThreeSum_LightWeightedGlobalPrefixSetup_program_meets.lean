-- Prove2me | Theorems.hex_9c.hex_6c.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalPrefixSetup_program_meets
-- name    : WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalPrefixSetup.program_meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T11:07:02.331672+00:00
-- url     : https://prove2.me/theorems/9c6cd104-fd16-476d-86ad-b7a90cc2b99c
-- title:
--   program_meets
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/LightTernaryPrefixSetup.lean#L164-L172
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/LightTernaryPrefixSetup.lean#L164-L172

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_26.hex_ae.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_EnumerationSetup
import Definitions.hex_00.hex_1d.Def_Submission_ThreeSum_LightNatPower
import Definitions.hex_a7.hex_ad.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_BankCanonical
import Definitions.hex_e4.hex_dd.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_DimensionBounds
import Definitions.hex_71.hex_05.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernaryPrefixSetup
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
import Theorems.hex_91.hex_b9.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedEnumerationSetup_program_meets
import Theorems.hex_0b.hex_57.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearEnumerationMain_program_meets

set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalPrefixSetup
open Light LightSubsetAddress WeightedAddresses WeightedBankEnumeration
open WeightedGlobalLocalParameters WeightedGlobalDimensionBounds
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
variable {lim : Limits} {P : Program}

theorem WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalPrefixSetup.program_meets {m j F dst bank work d : ℕ} (μ : ℕ→ ℤ)
    (hw : (lim.space:ℤ)≤ lim.word) (hbank : bank+nb m j≤ work)
    (hwork : work+(2*N m j+1)≤ dst) (hspace : dst+8≤ lim.space)
    (hword : (word m j F:ℤ)≤ lim.word) (hd : d+N m j+3≤ lim.depth) :
    Meets lim program 0 d [j,m,F,dst,bank,work] μ (time m j)
      (fun r ν=>r=(dst:ℤ) ∧ Seg ν dst (header m j F bank work) ∧
        Seg ν bank ((codes (N m j) (T m j)).map (fun (c:ℕ)=>(c:ℤ))) ∧
        Powers ν work (2*N m j) ∧ Kept μ ν bank) := by sorry
