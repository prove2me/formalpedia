-- Prove2me | Theorems.hex_a0.hex_c8.Thm_ThreeSum_WeightedGlobalArenaSelectedSigned_native_signed_zero
-- name    : ThreeSum.WeightedGlobalArenaSelectedSigned.native_signed_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T23:04:44.666331+00:00
-- url     : https://prove2.me/theorems/a0c818d2-7d40-4be7-a611-6fa83e7e0859
-- title:
--   Weighted Global Arena Selected Signed: native signed zero
-- statement:
--   Direct final-solver interface: exact literal signed native potential is
--   zero for the selected original row state.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaSelectedSigned.lean#L79-L96
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaSelectedSigned.lean#L79-L96

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_d6.hex_ab.Def_Submission_Weighted_Global_TernaryArenaSelectedTerminal
import Definitions.hex_a8.hex_20.Def_Submission_Weighted_Global_TernarySignedFeatureHash
import Definitions.hex_30.hex_c1.Def_Submission_Weighted_Global_TernaryArenaNativeComplete
import Definitions.hex_04.hex_0a.Def_Submission_Weighted_Global_TernaryArenaSelectedSigned
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaSelectedSigned
open TernarySignedReduction TernarySignedLayout WeightedGlobalNativeRequesterCoverage
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalArenaSelectedBudgets
open WeightedGlobalArenaSelectedTerminal WeightedGlobalArenaBudgetExistence WeightedGlobalCoverGoodMaps
set_option maxHeartbeats 5000000
variable {p m F : ℕ} [Fact p.Prime]

theorem ThreeSum.WeightedGlobalArenaSelectedSigned.native_signed_zero (maps : Fin F→Weight m p) (τ cap : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (I : Input) (A : Inputs)
    (K n U0 r U radix nA M C0 : ℕ) (s : State (p := p) A) (X B C : ℕ→ℤ)
    (hbudget : Budget maps τ cap Q (base I A.J nA) A K n U0
      (left U radix A.J B) (right U radix A.J C) (requester U radix A.J X) r s)
    (hb : 0<9*pairFactor m F K)
    (hdrift : (9*pairFactor m F K)^4*M^(4*K+3)≤(p^(2*K))^4)
    (hcover : n^2≤M^r) (hinit : U0^4≤C0*n^(8*K+5)) (hn : C0<n) :
    WeightedGlobalNativeTensorScore.pairedPotential
      (setup (r := r) maps τ cap Q
        (WeightedGlobalArenaNativeComplete.input I U radix nA (selectedHash A s r) X B C)) K A.J
      (fun j i => feature (leftRaw U radix A.J (B j)) i)
      (fun j i => feature (rightRaw U radix A.J (C j)) i)=0 := by sorry
