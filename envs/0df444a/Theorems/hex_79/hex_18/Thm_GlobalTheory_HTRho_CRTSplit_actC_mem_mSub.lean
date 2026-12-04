-- Prove2me | Theorems.hex_79.hex_18.Thm_GlobalTheory_HTRho_CRTSplit_actC_mem_mSub
-- name    : GlobalTheory.HTRho.CRTSplit.actC_mem_mSub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:44:27.099938+00:00
-- url     : https://prove2.me/theorems/7918cdb6-1642-5604-aaf2-d0018a72186f
-- title:
--   CRTSplit: act C mem m Sub
-- statement:
--   The CRTSplit construction uses the act C mem m Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterAugmentationSubspaceQuotientActionTop.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterAugmentationSubspaceQuotientActionTop.lean#L53-L59

import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
import Definitions.hex_10.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAugmentationSubspaceQuotientActionTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module GlobalTheory.HTRho GlobalTheory.UPel.Sm GlobalTheory.UPel.Sm.Model
noncomputable section
open GlobalTheory GlobalTheory.HTRho GlobalTheory.HTRho.CRTSplit
variable {k O C V : Type*} [Field k] [Ring O] [CommRing C] [Algebra C O] [AddCommGroup V] [Module k V]

theorem GlobalTheory.HTRho.CRTSplit.actC_mem_mSub (τ : O →+* Module.End k V) (χ : C →+* k) (f : MonoidAlgebra k C)
    (hf : chiC χ f = 0) (x : V) : actC τ f x ∈ mSub τ χ ⊤ := by sorry
