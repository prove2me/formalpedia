-- Prove2me | Theorems.hex_c2.hex_a5.Thm_ThreeSum_WeightedGlobalSignedPreparationBudget_digitConstant_pos
-- name    : ThreeSum.WeightedGlobalSignedPreparationBudget.digitConstant_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T13:29:03.670387+00:00
-- url     : https://prove2.me/theorems/c2a5cbb7-66ac-42f4-ae39-d8355c851b6e
-- title:
--   Weighted Global Signed Preparation Budget: digit Constant pos
-- statement:
--   The Weighted Global Signed Preparation Budget construction uses the digit Constant pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernarySignedPreparationBudget.lean#L33-L39
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernarySignedPreparationBudget.lean#L33-L39

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_f2.hex_2f.Def_Submission_Weighted_Global_TernarySignedParameters
import Definitions.hex_10.hex_fb.Def_Submission_ThreeSum_LightTernarySignedMatrix
import Definitions.hex_24.hex_19.Def_Submission_ThreeSum_LightTernaryCarryCodes
import Definitions.hex_16.hex_9a.Def_Submission_ThreeSum_LightTernaryCarryApply
import Definitions.hex_45.hex_6d.Def_Submission_Weighted_Global_TernarySignedPreparationBudget
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalSignedPreparationBudget
open Filter Real Asymptotics WeightedGlobalSignedPadding WeightedGlobalCoverScale
open WeightedGlobalPrincipalDimensions WeightedGlobalLocalParameters WeightedGlobalParameters
open scoped Topology

theorem ThreeSum.WeightedGlobalSignedPreparationBudget.digitConstant_pos {m b : ℕ} (hm : 0<m) (hb : 1<b) {κ : ℝ} (hκ : 0≤κ) :
    0<digitConstant m b κ := by sorry
