-- Prove2me | Theorems.hex_59.hex_83.Thm_ThreeSum_WeightedGlobalArenaCleanupLayout_unchanged_high
-- name    : ThreeSum.WeightedGlobalArenaCleanupLayout.unchanged_high
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T16:26:18.237195+00:00
-- url     : https://prove2.me/theorems/59831492-9446-46aa-9cbf-0d6e70aed74d
-- title:
--   Weighted Global Arena Cleanup Layout: unchanged high
-- statement:
--   The Weighted Global Arena Cleanup Layout construction uses the unchanged high property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaCleanupLayout.lean#L54-L67
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaCleanupLayout.lean#L54-L67

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_e1.hex_2b.Def_Submission_Weighted_Global_LightTernaryPreparedPostSelection
import Definitions.hex_a0.hex_72.Def_Submission_Weighted_Global_TernaryArenaLayout
import Definitions.hex_da.hex_bc.Def_Submission_Weighted_Global_TernaryArenaCleanupLayout
import Theorems.hex_26.hex_a4.Thm_ThreeSum_LightTernaryBankAssembly_layout
import Theorems.hex_35.hex_1f.Thm_ThreeSum_LightWeightedBankAssembly_layout

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaCleanupLayout
open Light WeightedGlobalArenaLayout LightOriginalSurvivors LightOriginalSurvivorPair
set_option maxHeartbeats 2000000

theorem ThreeSum.WeightedGlobalArenaCleanupLayout.unchanged_high {free C aBase nA bBase nB cBase nC q L : ℕ}
    {keysB keysC : ℕ→ℕ} {μ ν : ℕ→ℤ}
    (hcounts : nB+3*nC+1≤C) (hC : nC+1≤C)
    (h : (layout free C aBase nA bBase nB cBase nC q L).Unchanged keysB keysC μ ν)
    {x : ℕ} (hx : addr free C 18≤x) : ν x=μ x := by sorry
