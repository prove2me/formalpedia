-- Prove2me | Theorems.hex_c7.hex_2f.Thm_ThreeSum_WeightedGlobalActualSeedRuntime_canonical_all_prefix_bound
-- name    : ThreeSum.WeightedGlobalActualSeedRuntime.canonical_all_prefix_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T23:19:40.792545+00:00
-- url     : https://prove2.me/theorems/c72fa335-2ac7-44db-9762-2f45708a1215
-- title:
--   Weighted Global Actual Seed Runtime: canonical all prefix bound
-- statement:
--   The Weighted Global Actual Seed Runtime construction uses the canonical all prefix bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryActualSeedRuntime.lean#L700-L782
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryActualSeedRuntime.lean#L700-L782

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_d1.hex_5b.Def_Submission_Weighted_Global_TernaryActualPrefixRuntime
import Definitions.hex_c6.hex_1c.Def_Submission_Weighted_Global_TernaryArenaSeedCandidate
import Definitions.hex_61.hex_88.Def_Submission_Weighted_Global_TernaryArenaControllerCore
import Definitions.hex_60.hex_79.Def_Submission_Weighted_Global_TernarySeedCoefficientBudget
import Definitions.hex_d6.hex_1a.Def_Submission_Weighted_Global_LightTernaryPrefixStep
import Definitions.hex_6f.hex_78.Def_Submission_Weighted_Global_LightTernaryPrefixInit
import Definitions.hex_ee.hex_1f.Def_Submission_Weighted_Global_TernaryActualSeedRuntime
import Theorems.hex_66.hex_35.Thm_ThreeSum_WeightedGlobalArenaSourceCountSeed_seed
import Theorems.hex_f1.hex_4a.Thm_ThreeSum_WeightedGlobalArenaSourceSeed_seed

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalActualSeedRuntime
open Real Light Filter
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalNativeCompleteFrontend
open WeightedGlobalActualPrefixRuntime WeightedGlobalEntropyRates WeightedGlobalOversizePrime
open WeightedGlobalOversizeRates WeightedGlobalOversizeOverhead WeightedGlobalCoverScale
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
attribute [local instance] Classical.propDecidable

theorem ThreeSum.WeightedGlobalActualSeedRuntime.canonical_all_prefix_bound {K k b m n U κ F carries D0 E B : ℕ}
    (maps : Fin F→Weight m (nativePrime K m)) (Q : WeightedGlobalGoodOutputCatalog.Output m)
    (I : ℕ→Input) (A : Inputs)
    (D : (j seed : ℕ)→LightWeightedGlobalSeedScoreFactory.Data (config (nativePrime K m) j (I j) A seed))
    (hDB : ∀j≤radixLength m n,∀s, (D j s).bB≤B)
    (hDC : ∀j≤radixLength m n,∀s, (D j s).bC≤B)
    (hDO : ∀j≤radixLength m n,∀s, (D j s).bO≤B)
    (hK : 0<K) (hk : 0<k) (hgood : GoodBlock K m) (hn : 1<n)
    (hJ : radixLength m n≤A.J) (hU : U≤n^κ)
    (hFpos : 0<F) (hF : F≤(nativeFamily K m k).length)
    (hb : WeightedGlobalActualPrefixRuntime.localFactor m≤b) (hcarries : 1≤carries)
    (hB : ∀j≤radixLength m n,(I j).nB≤n) (hC : ∀j≤radixLength m n,(I j).nC≤n)
    (hrequest : ∀j≤radixLength m n,(I j).requesterCount≤n*carries)
    (hposL : 1≤(localRecords maps (WeightedGlobalCoverCapParameters.sourceCap m (nativePrime K m)) false).length)
    (hposR : 1≤(localRecords maps (WeightedGlobalCoverCapParameters.sourceCap m (nativePrime K m)) true).length)
    (hword : ∀j≤radixLength m n,WeightedGlobalFrontendResources.eulerBound (N m j)
      (valueCap (r:=j) maps (WeightedGlobalCoverCapParameters.sourceCap m (nativePrime K m)) (I j))≤D0*(n+U+1)^E)
    (htime : ∀j≤radixLength m n,(I j).queryTime≤WeightedGlobalCountFrontendBudget.queryMax m j
      (nativeHost (K:=K) (k:=k) j maps Q (I j)).front.f (nativeHost (K:=K) (k:=k) j maps Q (I j)).front.g)
    (c d : ℕ) (hpoly : b≤c*(fixedLength m+1)^d) :
    (allPrefixTime (K:=K) (k:=k) maps Q I A D n:ℝ)≤
      prefixConstant K k c d m F D0 E κ B*
        (A.J+1:ℕ)^(seedPolynomialD K (nativePrime K m) B+6)*(carries:ℝ)*
          (n:ℝ)^fullExponent K k c d m:= by sorry
