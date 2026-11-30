-- Prove2me | Theorems.hex_8a.hex_ae.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalParameters_all_costs_lt_target
-- name    : WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalParameters.all_costs_lt_target
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T10:07:25.393073+00:00
-- url     : https://prove2.me/theorems/8aae8182-7d78-42ad-953b-bb94836d4564
-- title:
--   all_costs_lt_target
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/GlobalParameters.lean#L256-L258
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/GlobalParameters.lean#L256-L258

import Definitions.hex_1f.hex_ac.Def_Submission_Weighted_Parameters_w3sum_e1ae71d
import Definitions.hex_cb.hex_a3.Def_Submission_ThreeSum_BinomialEntropy
import Definitions.hex_3d.hex_ef.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalParameters
import Theorems.hex_69.hex_ec.Thm_ThreeSum_Parameters_all_costs_lt_target

set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalParameters
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalParameters.all_costs_lt_target : ∀ t ∈ costLedger, t < targetExponent := by sorry
