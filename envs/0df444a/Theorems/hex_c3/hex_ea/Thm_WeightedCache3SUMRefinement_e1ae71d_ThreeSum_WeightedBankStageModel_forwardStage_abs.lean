-- Prove2me | Theorems.hex_c3.hex_ea.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedBankStageModel_forwardStage_abs
-- name    : WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedBankStageModel.forwardStage_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T10:10:06.982207+00:00
-- url     : https://prove2.me/theorems/c3eac4b1-47dd-4a72-9999-3f958e7dc241
-- title:
--   forwardStage_abs
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/BankStageModel.lean#L105-L115
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/BankStageModel.lean#L105-L115

import Definitions.hex_79.hex_ea.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Cache
import Definitions.hex_ec.hex_41.Def_Submission_ThreeSum_TernaryFrozenQueryStages
import Definitions.hex_ac.hex_01.Def_Submission_ThreeSum_TernaryTransform
import Definitions.hex_46.hex_a4.Def_Submission_ThreeSum_LightTernaryMetadata
import Definitions.hex_e4.hex_78.Def_Submission_ThreeSum_LightTernaryPass
import Definitions.hex_de.hex_2a.Def_Submission_ThreeSum_LightTernaryInversePass
import Definitions.hex_82.hex_92.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_BankStageModel
set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedBankStageModel
open ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryQuery
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages
set_option maxHeartbeats 3000000

theorem WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedBankStageModel.forwardStage_abs {N : ℕ} (K : ℕ) (hK : K≤N) (F : TritWord N→ℤ) (V : ℕ)
    (hF : ∀ R, |F R|≤(V : ℤ)) (R : TritWord N) :
    |forwardStage K F R|≤((4^K : ℕ) : ℤ)*(V : ℤ) := by sorry
