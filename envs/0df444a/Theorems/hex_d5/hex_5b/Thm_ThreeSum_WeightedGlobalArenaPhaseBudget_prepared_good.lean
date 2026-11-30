-- Prove2me | Theorems.hex_d5.hex_5b.Thm_ThreeSum_WeightedGlobalArenaPhaseBudget_prepared_good
-- name    : ThreeSum.WeightedGlobalArenaPhaseBudget.prepared_good
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T01:08:17.461215+00:00
-- url     : https://prove2.me/theorems/d55baeff-2e94-4707-91ab-242364e8d203
-- title:
--   Weighted Global Arena Phase Budget: prepared good
-- statement:
--   Actual normalized preprocessing and actual prelude dimensions yield the
--   literal phase selector witness at every prefix. There is no good-row,
--   contraction, previous-budget or source-injectivity premise.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaPhaseBudget.lean#L88-L136
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaPhaseBudget.lean#L88-L136

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_d3.hex_82.Def_Submission_Weighted_Global_TernaryArenaPhase
import Definitions.hex_b7.hex_21.Def_Submission_Weighted_Global_TernaryPreparedOriginals
import Definitions.hex_9e.hex_0d.Def_Submission_Weighted_Global_TernaryArenaSignedSelection
import Definitions.hex_f4.hex_df.Def_Submission_Weighted_Global_TernaryArenaFixedParameters
import Definitions.hex_e3.hex_3a.Def_Submission_Weighted_Global_TernaryArenaPhaseBudget
import Theorems.hex_eb.hex_02.Thm_ThreeSum_LightWeightedGlobalControllerFactory_Candidate_run
import Theorems.hex_75.hex_3c.Thm_ThreeSum_LightWeightedGlobalControllerFactory_SpanGuard_run
import Theorems.hex_70.hex_34.Thm_ThreeSum_LightWeightedGlobalControllerFactory_run
import Theorems.hex_6d.hex_2a.Thm_ThreeSum_LightWeightedGlobalPrefixPhases_LoopPlan_run
import Theorems.hex_8a.hex_87.Thm_ThreeSum_LightWeightedGlobalPrefixPhases_Phase_run
import Theorems.hex_3c.hex_ce.Thm_ThreeSum_LightWeightedGlobalPrefixStep_PrepareReady_run
import Theorems.hex_3e.hex_87.Thm_ThreeSum_LightWeightedGlobalSeedScoreFactory_Ready_run
import Theorems.hex_2d.hex_7e.Thm_ThreeSum_LightWeightedGlobalTensorFactory_Ready_run
import Theorems.hex_d6.hex_fb.Thm_ThreeSum_TernarySourceExecutionFactory_Ready_run
import Theorems.hex_42.hex_28.Thm_ThreeSum_WeightedCountExecutionFactory_Ready_run
import Theorems.hex_47.hex_42.Thm_ThreeSum_WeightedGlobalArenaScoreScan_initial
import Theorems.hex_ae.hex_6c.Thm_ThreeSum_WeightedSourceCountExecutionFactory_Ready_run

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaPhaseBudget
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalArenaSelectedBudgets
open WeightedGlobalArenaSeedData WeightedGlobalArenaBudgetExistence WeightedGlobalArenaFamilyBudget
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters TernaryExtensionEncoding
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
variable {p m F N : ℕ} [Fact p.Prime]
variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]

theorem ThreeSum.WeightedGlobalArenaPhaseBudget.prepared_good (maps : Fin F→Weight m p) (τ cap V scoreBound : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (free n U radix K C0 weightCap queryTime menu j : ℕ)
    (A B C : List ℤ) (e : (E×E)≃Fin N) (ℓ : E→ₗ[ZMod p] ZMod p)
    (catalogs : ℕ→ℕ→ℕ→ℕ) (catalog : ℕ→ℕ→ℕ)
    (hmeta : WeightedGlobalPreparedOriginals.Metadata n U A B C)
    (hK : 0<K) (hb : 1<radix) (hp : 2*radix<p) (hℓ : ℓ≠0)
    (hdet : (2*K).factorial*radix^(2*K)<p)
    (hj : j<LightWeightedGlobalDimensions.r (WeightedGlobalCoverScale.outputSize m) n)
    (hcard : Fintype.card E=p^(menuDegree p
      (LightWeightedGlobalDimensions.J (WeightedGlobalCoverScale.outputSize m) radix n U+2) K)) :
    let J := LightWeightedGlobalDimensions.J (WeightedGlobalCoverScale.outputSize m) radix n U
    let I := WeightedGlobalPreparedOriginals.input free n U J C0 weightCap queryTime A B C
    let AP := WeightedGlobalPreparedOriginals.inputs free n J menu A B C
    let L := WeightedGlobalArenaSelectedSigned.left U radix J (fun i => B.getD i 0)
    let R := WeightedGlobalArenaSelectedSigned.right U radix J (fun i => C.getD i 0)
    let O := WeightedGlobalArenaSelectedSigned.requester U radix J (fun i => A.getD i 0)
    let U0 := LightTernaryInitialBudgets.initial K radix n J (A.length*2^J)
    let s := run maps τ cap U V scoreBound Q I AP radix K n U0 e ℓ L R O catalogs j
    ∃i<N,LightTernaryRowSelector.Good
      (WeightedGlobalArenaPhase.family maps τ cap radix Q I AP j radix ℓ (seedAt e) L R O s catalog).flag
      (WeightedGlobalArenaPhase.family maps τ cap radix Q I AP j radix ℓ (seedAt e) L R O s catalog).scoreB
      (WeightedGlobalArenaPhase.family maps τ cap radix Q I AP j radix ℓ (seedAt e) L R O s catalog).scoreC
      ((WeightedGlobalArenaPhase.family maps τ cap radix Q I AP j radix ℓ (seedAt e) L R O s catalog).scoreP K)
      (p^(j+1)) (p^(j+1)) ((p^(2*K))^(j+1)) (9^(j+1)*n^2) (9^(j+1)*n^2)
      (U0*((9*pairFactor m F K)*(2^((fixedPi m 2)*K)))^(j+1)) i := by sorry
