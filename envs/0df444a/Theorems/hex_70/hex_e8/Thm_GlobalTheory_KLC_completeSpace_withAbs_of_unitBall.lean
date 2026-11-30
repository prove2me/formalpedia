-- Prove2me | Theorems.hex_70.hex_e8.Thm_GlobalTheory_KLC_completeSpace_withAbs_of_unitBall
-- name    : GlobalTheory.KLC.completeSpace_withAbs_of_unitBall
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:44:25.301915+00:00
-- url     : https://prove2.me/theorems/70e8c1f8-0551-432d-ba14-947c2cd1dd13
-- title:
--   KLC: complete Space with Abs of unit Ball
-- statement:
--   The KLC construction uses the complete Space with Abs of unit Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAbsoluteValueCompleteSpaceOfDvr.lean#L8-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAbsoluteValueCompleteSpaceOfDvr.lean#L8-L71

import Mathlib
import Definitions.hex_b1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAbsoluteValueCompleteSpaceOfDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal TensorProduct
open GlobalTheory GlobalTheory.KLC
open IsDedekindDomain

theorem GlobalTheory.KLC.completeSpace_withAbs_of_unitBall (R K : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K]
    [Algebra R K] [IsFractionRing R K] (f : AbsoluteValue K ℝ)
    (h : ∀ x : K, f x ≤ 1 ↔ x ∈ Set.range (algebraMap R K)) :
    CompleteSpace (WithAbs f) := by sorry
