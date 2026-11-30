-- Prove2me | Theorems.hex_67.hex_3b.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalPrefixLoop_prefix_length
-- name    : WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalPrefixLoop.prefix_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T11:58:57.862926+00:00
-- url     : https://prove2.me/theorems/673b500c-2704-4989-b53e-aa79ec0715eb
-- title:
--   prefix_length
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/LightTernaryPrefixLoop.lean#L118-L122
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/LightTernaryPrefixLoop.lean#L118-L122

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_00.hex_5f.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernarySeedController
import Definitions.hex_71.hex_05.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernaryPrefixSetup
import Definitions.hex_12.hex_fe.Def_Submission_ThreeSum_LightTernaryInitialKeys
import Definitions.hex_06.hex_1c.Def_Submission_ThreeSum_LightTernaryCommitKeys
import Definitions.hex_f3.hex_e0.Def_Submission_ThreeSum_LightTernaryCommitSpan
import Definitions.hex_4f.hex_d5.Def_Submission_ThreeSum_LightTernaryRepeatWord
import Definitions.hex_86.hex_95.Def_Submission_ThreeSum_LightTernaryBudgetStep
import Definitions.hex_f4.hex_05.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernaryPrefixLoop
set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalPrefixLoop
open Light
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000

theorem WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalPrefixLoop.prefix_length (p R S K : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (xl yl zl xr yr zr : List ℤ) :
    (priorProcs p R S K raws words maps xl yl zl xr yr zr).length=190 := by sorry
