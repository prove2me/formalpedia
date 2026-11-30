-- Prove2me | Theorems.hex_a7.hex_c3.Thm_ThreeSum_WeightedGlobalMomentChannelResources_right_word_le
-- name    : ThreeSum.WeightedGlobalMomentChannelResources.right_word_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T15:34:43.992267+00:00
-- url     : https://prove2.me/theorems/a7c388ce-28be-4bd9-9b90-1a686ac3d73b
-- title:
--   Weighted Global Moment Channel Resources: right word le
-- statement:
--   The Weighted Global Moment Channel Resources construction uses the right word le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryMomentChannelResources.lean#L62-L70
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryMomentChannelResources.lean#L62-L70

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_70.hex_54.Def_Submission_Weighted_Global_TernaryMomentDetectorResources
import Definitions.hex_09.hex_30.Def_Submission_Weighted_Global_TernaryPhysicalPairWordBounds
import Definitions.hex_a2.hex_4f.Def_Submission_ThreeSum_TernaryMomentSchedule
import Definitions.hex_c5.hex_c7.Def_Submission_Weighted_Global_TernaryMomentChannelResources
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalMomentChannelResources
open WeightedGlobalMomentWeightBounds WeightedGlobalNativeMomentBounds StageBounds

theorem ThreeSum.WeightedGlobalMomentChannelResources.right_word_le (B U K : ℕ) : rightWord U K≤(need B U K).word := by sorry
