-- Prove2me | Theorems.hex_61.hex_d3.Thm_ThreeSum_WeightedGlobalActualPrefixRuntime_canonical_source_prefix_bound
-- name    : ThreeSum.WeightedGlobalActualPrefixRuntime.canonical_source_prefix_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T17:10:00.174551+00:00
-- url     : https://prove2.me/theorems/61d3994f-56b9-4147-832e-636e50c023ba
-- title:
--   Weighted Global Actual Prefix Runtime: canonical source prefix bound
-- statement:
--   Actual source execution under native dimensions, before the remaining
--   polylogarithmic tensor and menu loops are charged.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryActualPrefixRuntime.lean#L467-L498
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryActualPrefixRuntime.lean#L467-L498

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_f0.hex_3d.Def_Submission_ThreeSum_LightTernarySourceHostBudget
import Definitions.hex_a6.hex_c5.Def_Submission_ThreeSum_TernaryWantedDictionaryFiber
import Definitions.hex_a2.hex_52.Def_Submission_Weighted_Global_TernaryArenaQueryTime
import Definitions.hex_ff.hex_f2.Def_Submission_Weighted_Global_TernaryOversizeDimensions
import Definitions.hex_52.hex_cc.Def_Submission_Weighted_Global_TernaryMomentReporterBudget
import Definitions.hex_40.hex_a6.Def_Submission_Weighted_Global_LightTernarySeedControllerBudget
import Definitions.hex_5e.hex_3f.Def_Submission_Weighted_Global_LightTernarySeedScoreFactory
import Definitions.hex_45.hex_6d.Def_Submission_Weighted_Global_TernarySignedPreparationBudget
import Definitions.hex_13.hex_bf.Def_Submission_Weighted_Global_TernaryExtensionBudget
import Definitions.hex_d1.hex_5b.Def_Submission_Weighted_Global_TernaryActualPrefixRuntime
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalActualPrefixRuntime
open Light Real Filter Asymptotics
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalNativeCompleteFrontend
open WeightedGlobalEntropyRates WeightedGlobalDimensionBounds WeightedGlobalOversizePrime
open WeightedGlobalOversizeRates WeightedGlobalOversizeOverhead WeightedGlobalCoverScale
open scoped BigOperators Topology
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
attribute [local instance] Classical.propDecidable

theorem ThreeSum.WeightedGlobalActualPrefixRuntime.canonical_source_prefix_bound {K k b m n j F : ℕ}
    (maps : Fin F→Weight m (nativePrime K m)) (I : Input) (right : Bool)
    (hK : 0<K) (hk : 0<k) (hgood : GoodBlock K m) (hn : 1<n)
    (hj : j≤radixLength m n) (hb17 : 17≤b) (hFpos : 0<F)
    (hF : F≤(nativeFamily K m k).length) (hNL : (if right then I.nC else I.nB)≤n)
    (hpos : 1≤(localRecords maps (WeightedGlobalCoverCapParameters.sourceCap m (nativePrime K m)) right).length)
    (c d : ℕ) (hb : b≤c*(fixedLength m+1)^d) :
    ((source (r:=j) maps (WeightedGlobalCoverCapParameters.sourceCap m (nativePrime K m)) I right).runtime:ℝ)≤
      (8000*(2*fixedLength m+3*nativePrime K m+6)*(F*endpointSize m+3):ℕ)*
        volumeConstant K k c d m*(j+1:ℕ)*(n:ℝ)^fullExponent K k c d m := by sorry
