-- Prove2me | Theorems.hex_7b.hex_92.Thm_ThreeSum_WeightedGlobalArenaCapacity_polyBound_le_capacity
-- name    : ThreeSum.WeightedGlobalArenaCapacity.polyBound_le_capacity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T13:45:34.165906+00:00
-- url     : https://prove2.me/theorems/7b92cdb4-5331-40ab-8e92-0e2f2f28dfce
-- title:
--   Weighted Global Arena Capacity: poly Bound le capacity
-- statement:
--   The Weighted Global Arena Capacity construction uses the poly Bound le capacity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaCapacity.lean#L16-L25
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaCapacity.lean#L16-L25

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_a0.hex_72.Def_Submission_Weighted_Global_TernaryArenaLayout
import Definitions.hex_9e.hex_f0.Def_Submission_ThreeSumApsp_Lang_Tasks
import Definitions.hex_51.hex_d3.Def_Submission_Weighted_Global_TernaryArenaCapacity
set_option autoImplicit false
open ThreeSum ThreeSum.WeightedGlobalArenaCapacity
open Light WeightedGlobalArenaLayout

theorem ThreeSum.WeightedGlobalArenaCapacity.polyBound_le_capacity (s k n U : ℕ) :
    polyBound s k [n,U]≤capacity (2^s) (2*k) (n+U) := by sorry
