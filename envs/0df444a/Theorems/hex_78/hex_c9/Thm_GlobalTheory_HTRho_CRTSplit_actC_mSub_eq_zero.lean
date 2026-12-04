-- Prove2me | Theorems.hex_78.hex_c9.Thm_GlobalTheory_HTRho_CRTSplit_actC_mSub_eq_zero
-- name    : GlobalTheory.HTRho.CRTSplit.actC_mSub_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:45:03.100396+00:00
-- url     : https://prove2.me/theorems/78c9ea0c-0092-54d6-9940-320f66cc621d
-- title:
--   CRTSplit: act C m Sub eq zero
-- statement:
--   The CRTSplit construction uses the act C m Sub eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterAugmentationSubspaceQuotientActionTop.lean#L61-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterAugmentationSubspaceQuotientActionTop.lean#L61-L80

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

theorem GlobalTheory.HTRho.CRTSplit.actC_mSub_eq_zero {Idx : Type*} (τ : O →+* Module.End k V) (χ : Idx → C →+* k)
    (hJ : jSub τ χ ⊤ = ⊥) (i : Idx) (e : MonoidAlgebra k C) (he : ∀ l, l ≠ i → chiC (χ l) e = 0)
    (y : V) (hy : y ∈ mSub τ (χ i) ⊤) : actC τ e y = 0 := by sorry
