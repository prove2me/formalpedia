-- Prove2me | Theorems.hex_80.hex_eb.Thm_ThreeSum_WeightedGlobalColoredNonemptyExecution_ends
-- name    : ThreeSum.WeightedGlobalColoredNonemptyExecution.ends
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T04:29:20.835201+00:00
-- url     : https://prove2.me/theorems/80eb17ff-11e7-4ae2-8f3e-b93a7a71c318
-- title:
--   Weighted Global Colored Nonempty Execution: ends
-- statement:
--   The Weighted Global Colored Nonempty Execution construction uses the ends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryColoredNonemptyExecution.lean#L37-L121
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryColoredNonemptyExecution.lean#L37-L121

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_e8.hex_e2.Def_Submission_Weighted_Global_TernaryColoredLoopCall
import Definitions.hex_98.hex_79.Def_Submission_Weighted_Global_TernaryColoredFinishCall
import Definitions.hex_7a.hex_46.Def_Submission_Weighted_Global_TernaryColoredPreparationFields
import Definitions.hex_ef.hex_6d.Def_Submission_Weighted_Global_TernaryColoredInitializationResources
import Definitions.hex_89.hex_bb.Def_Submission_Weighted_Global_TernaryColoredProgramIdentity
import Definitions.hex_76.hex_82.Def_Submission_Weighted_Global_TernaryColoredNonemptyExecution
import Theorems.hex_ae.hex_f8.Thm_ThreeSum_Karatsuba_CoeffBound_mem
import Definitions.hex_16.hex_f9.Def_WeightedCache3SUM_Alias_2355ab610500aa6c
import Theorems.hex_c1.hex_8b.Thm_ThreeSum_LightTernaryFixedChannelLoop_ends
import Theorems.hex_f2.hex_ac.Thm_ThreeSum_LightWeightedGlobalPrefixFinish_ends
import Theorems.hex_8e.hex_0f.Thm_ThreeSum_ReportingHostRelocation_ends
import Theorems.hex_ad.hex_e7.Thm_ThreeSum_WeightedGlobalArenaFixedParameters_cutoff
import Theorems.hex_47.hex_42.Thm_ThreeSum_WeightedGlobalArenaScoreScan_initial

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalColoredNonemptyExecution
open Light WeightedGlobalConcreteProfile WeightedGlobalColoredLoopSetup WeightedGlobalArenaLayout WeightedGlobalLocalParameters
open LightWeightedGlobalColoredSolver LightWeightedGlobalColoredInitializationProof
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
variable {κ : ℕ}

theorem ThreeSum.WeightedGlobalColoredNonemptyExecution.ends {lim : Limits} {d : ℕ} (P : Profile κ) (n free menu c : ℕ)
    (A B C oldA oldB oldC : List ℤ) (initial : ℕ→ℤ) (locals : List ℤ)
    [Fact (Irreducible (WeightedGlobalComputedExtensionMenu.modulus P.p (dim P n) c))]
    (hcutoff : P.cutoff≤n) (hneed : (P.colorNeed n (n^κ)).Ok lim free d)
    (hmeta : WeightedGlobalPreparedOriginals.Metadata n (n^κ) A B C)
    (NA : LightTernaryColorPrelude.Normalized initial (LightTernaryColorPrelude.av free n) n oldA A)
    (NB : LightTernaryColorPrelude.Normalized initial (LightTernaryColorPrelude.bv free n) n oldB B)
    (NC : LightTernaryColorPrelude.Normalized initial (LightTernaryColorPrelude.cv free n) n oldC C)
    (hheader : Seg initial (LightWeightedGlobalColorPreparation.headerAt free n (LightColorParametersCosts.width n))
      (LightWeightedGlobalColorPreparationProof.header free n (n^κ) (rounds P n) (J P n) (q P n) menu A B C))
    (hOriginals : WeightedGlobalArenaPrefixInputs.Originals (input P n free A B C) (arrays P n free menu A B C)
      (q P n*q P n) P.radix P.radix n
      (WeightedGlobalComputedExtensionMenu.functional (p:=P.p) (c:=c) (dim_pos P n))
      (WeightedGlobalArenaFamilyBudget.seedAt (WeightedGlobalComputedExtensionMenu.seeds (p:=P.p) (d:=dim P n) (c:=c)))
      (WeightedGlobalArenaSelectedSigned.left (n^κ) P.radix (J P n) (fun i=>B.getD i 0))
      (WeightedGlobalArenaSelectedSigned.right (n^κ) P.radix (J P n) (fun i=>C.getD i 0))
      (WeightedGlobalArenaSelectedSigned.requester (n^κ) P.radix (J P n) (fun i=>A.getD i 0)) initial)
    (h1 : frame locals 1=(n:ℤ))
    (h5 : frame locals 5=(LightWeightedGlobalColorPreparation.headerAt free n (LightColorParametersCosts.width n):ℤ)) :
    let S:=setup P n free menu c A B C initial
    Ends lim P.color d (initChunk P.p (4^fixedLength P.m) P.F (tail P)) ⟨frame locals,initial⟩
      (LightWeightedGlobalArenaTemplate.time P.allocation.E+LightTernaryInitialBudgets.time P.K+
        S.initTime+postTime P n free menu c A B C initial+8000)
      (fun σ=>σ.loc 0=(if ∃i<A.length,∃j<B.length,∃k<C.length,
          C.getD k 0=A.getD i 0+B.getD j 0 then 1 else 0:ℤ) ∧
        Kept initial σ.mem (input P n free A B C).free) := by sorry
