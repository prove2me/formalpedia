-- Prove2me | Theorems.hex_75.hex_cb.Thm_ThreeSum_WeightedGlobalArenaFinalMetadata_keep_bank
-- name    : ThreeSum.WeightedGlobalArenaFinalMetadata.keep_bank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T23:02:40.586194+00:00
-- url     : https://prove2.me/theorems/75cb313f-5f5b-41f2-b448-6f4c0a2fcb5b
-- title:
--   Weighted Global Arena Final Metadata: keep bank
-- statement:
--   The Weighted Global Arena Final Metadata construction uses the keep bank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaFinalMetadata.lean#L23-L38
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaFinalMetadata.lean#L23-L38

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_9b.hex_63.Def_Submission_Weighted_Global_TernaryArenaSeedScoreReady
import Definitions.hex_bd.hex_f2.Def_Submission_Weighted_Global_TernaryArenaPostMemory
import Definitions.hex_11.hex_c4.Def_Submission_Weighted_Global_LightTernaryControllerFull
import Definitions.hex_88.hex_56.Def_Submission_Weighted_Global_TernaryArenaPrefixCommit
import Definitions.hex_c6.hex_1c.Def_Submission_Weighted_Global_TernaryArenaSeedCandidate
import Definitions.hex_f4.hex_ba.Def_Submission_Weighted_Global_TernaryArenaFinalMetadata
import Theorems.hex_66.hex_35.Thm_ThreeSum_WeightedGlobalArenaSourceCountSeed_seed
import Theorems.hex_f1.hex_4a.Thm_ThreeSum_WeightedGlobalArenaSourceSeed_seed

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaFinalMetadata
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate
open LightWeightedGlobalSeedScoreFactory LightWeightedGlobalControllerFactory WeightedGlobalArenaPostMemory
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
variable {p m F r : ℕ} [Fact p.Prime]

theorem ThreeSum.WeightedGlobalArenaFinalMetadata.keep_bank {I : Input} {A : Inputs} {seed K : ℕ}
    {D : Candidate (config p r I A seed)} {μ ν : ℕ→ℤ}
    (H : D.Done K μ ν) (hs : seed<I.capacity) (hcap : 106≤I.capacity)
    {x : ℕ} (hlo : addr I.free I.capacity 13≤x) (hhi : x<addr I.free I.capacity 16) :
    ν x=μ x := by sorry
