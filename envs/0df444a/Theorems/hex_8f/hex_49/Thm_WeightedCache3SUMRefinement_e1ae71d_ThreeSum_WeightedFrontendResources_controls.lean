-- Prove2me | Theorems.hex_8f.hex_49.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedFrontendResources_controls
-- name    : WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedFrontendResources.controls
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T11:19:06.706256+00:00
-- url     : https://prove2.me/theorems/8f4943d1-5439-4264-be4f-fa3a1012c368
-- title:
--   controls
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/FrontendResources.lean#L65-L81
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/FrontendResources.lean#L65-L81

import Definitions.hex_14.hex_79.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_CountFrontend
import Definitions.hex_1d.hex_8d.Def_Submission_ThreeSum_PolynomialResources
import Definitions.hex_b8.hex_e3.Def_Submission_ThreeSum_ArithmeticStageBounds
import Definitions.hex_e1.hex_3e.Def_Submission_ThreeSum_TernaryRadixOverhead
import Definitions.hex_c7.hex_8b.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_FrontendResources
set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedFrontendResources
open Light ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryEuler
open ThreeSum.LightWeightedNearPair ThreeSum.LightWeightedQueryPlan
open ThreeSum.WeightedBankStageModel ThreeSum.LightWeightedPreparedWanted
open Filter StageBounds ThreeSum.TernaryCodeSemantics
open scoped Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

theorem WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedFrontendResources.controls (N nb groups count R A : ℕ) :
    nb+R+2^(2*N+1)+2740*N+3000≤ word N nb groups count R A ∧
    2741*N+R+3200≤ word N nb groups count R A ∧
    4*eulerBound N A+8*N+16≤ word N nb groups count R A ∧
    4^(N+1)≤ word N nb groups count R A ∧
    4*sourceZeta N A+3≤ word N nb groups count R A ∧
    (sourceZeta N A)^2≤ word N nb groups count R A ∧
    4*4^N*(sourceZeta N A)^2+3≤ word N nb groups count R A ∧
    groups+1≤ word N nb groups count R A ∧
    count+1≤ word N nb groups count R A := by sorry
