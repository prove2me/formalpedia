-- Prove2me | Theorems.hex_5f.hex_a3.Thm_ThreeSum_WeightedGlobalActualColoredRuntime_Fits_host_bounds
-- name    : ThreeSum.WeightedGlobalActualColoredRuntime.Fits.host_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T23:46:53.172196+00:00
-- url     : https://prove2.me/theorems/5fa3b1a4-e3ed-4193-b3d6-5c6feb4a0085
-- title:
--   Fits: host bounds
-- statement:
--   The Fits construction uses the host bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryActualColoredRuntime.lean#L229-L238
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryActualColoredRuntime.lean#L229-L238

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_e7.hex_6c.Def_Submission_Weighted_Global_TernaryActualRuntimeParameters
import Definitions.hex_d7.hex_c2.Def_Submission_Weighted_Global_LightTernaryColorPreparationProof
import Definitions.hex_e1.hex_2b.Def_Submission_Weighted_Global_LightTernaryPreparedPostSelection
import Definitions.hex_00.hex_49.Def_Submission_Weighted_Global_TernaryFastProgramBudget
import Definitions.hex_a5.hex_e0.Def_Submission_Weighted_Global_TernaryActualCleanupRuntime
import Definitions.hex_dc.hex_6f.Def_Submission_Weighted_Global_TernaryActualColoredRuntime
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalActualColoredRuntime
open Light Real Filter StageBounds ArithmeticStageBounds
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalNativeCompleteFrontend
open WeightedGlobalActualPrefixRuntime WeightedGlobalActualSeedRuntime WeightedGlobalEntropyRates
open WeightedGlobalOversizePrime WeightedGlobalOversizeRates WeightedGlobalOversizeOverhead WeightedGlobalCoverScale
open scoped Topology BigOperators
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
attribute [local instance] Classical.propDecidable

theorem ThreeSum.WeightedGlobalActualColoredRuntime.Fits.host_bounds {K k m F β κ n D E B : ℕ}
    {maps : Fin F→Weight m (nativePrime K m)} {Q : WeightedGlobalGoodOutputCatalog.Output m}
    {S : State K m} (H : Fits (k:=k) maps Q S β κ n D E B) :
    ∀j≤radixLength m n,NativeBounds (k:=k) maps Q (hostInputs S n j)
      n (n^κ) κ (2^S.arena.J) D E j:= by sorry
