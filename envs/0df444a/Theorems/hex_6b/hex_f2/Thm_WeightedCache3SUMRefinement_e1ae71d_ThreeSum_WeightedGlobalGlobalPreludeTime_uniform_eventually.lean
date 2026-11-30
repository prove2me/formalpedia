-- Prove2me | Theorems.hex_6b.hex_f2.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalGlobalPreludeTime_uniform_eventually
-- name    : WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalGlobalPreludeTime.uniform_eventually
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T12:17:43.269669+00:00
-- url     : https://prove2.me/theorems/6bf2121d-1a06-4d74-aff5-00a0749fa538
-- title:
--   uniform_eventually
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/TernaryGlobalPreludeTime.lean#L70-L82
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/TernaryGlobalPreludeTime.lean#L70-L82

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_8d.hex_22.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryGlobalPreludeResources
import Definitions.hex_1f.hex_a4.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightExtensionBackendSetupBudget
import Definitions.hex_cf.hex_cd.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernaryDimensionsTime
import Definitions.hex_7a.hex_2a.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryGlobalPreludeTime
set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalGlobalPreludeTime
open Light LightWeightedGlobalGlobalPrelude LightExtensionBackendLayout
open Filter WeightedGlobalCoverScale
set_option maxHeartbeats 4000000

theorem WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalGlobalPreludeTime.uniform_eventually {m b p K κ : ℕ} [Fact p.Prime] (hm : 0<m) (hb : 1<b)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (uniformTime (outputSize m) b p K κ n:ℝ)≤(n:ℝ)^ε := by sorry
