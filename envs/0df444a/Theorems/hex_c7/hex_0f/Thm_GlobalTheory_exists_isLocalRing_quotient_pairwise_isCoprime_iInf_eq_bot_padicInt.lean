-- Prove2me | Theorems.hex_c7.hex_0f.Thm_GlobalTheory_exists_isLocalRing_quotient_pairwise_isCoprime_iInf_eq_bot_padicInt
-- name    : GlobalTheory.exists_isLocalRing_quotient_pairwise_isCoprime_iInf_eq_bot_padicInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:26:04.187961+00:00
-- url     : https://prove2.me/theorems/c70f8241-c285-47d2-b85b-05d96a8c992b
-- title:
--   Global Theory: exists is Local Ring quotient pairwise is Coprime i Inf eq bot padic Int
-- statement:
--   The Global Theory construction uses the exists is Local Ring quotient pairwise is Coprime i Inf eq bot padic Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsLocalRingQuotientPairwiseIsCoprimeIInfEq.lean#L8-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsLocalRingQuotientPairwiseIsCoprimeIInfEq.lean#L8-L32

import Mathlib
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_8a.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLocalRingQuotientPairwiseIsCoprimeIInfEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Function
open GlobalTheory

theorem GlobalTheory.exists_isLocalRing_quotient_pairwise_isCoprime_iInf_eq_bot_padicInt :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (A : Type) [CommRing A] [Algebra ℤ_[ℓ] A] [Module.Finite ℤ_[ℓ] A],
      ∃ (ι : Type) (_ : Fintype ι) (I : ι → Ideal A),
        (∀ i, IsLocalRing (A ⧸ I i)) ∧ Pairwise (IsCoprime on I) ∧ ⨅ i, I i = ⊥ := by sorry
