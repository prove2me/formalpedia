-- Prove2me | Theorems.hex_d6.hex_8d.Thm_GlobalTheory_FinRingNorm_finiteRing_sq_sub_mul_sq_eq_of_card
-- name    : GlobalTheory.FinRingNorm.finiteRing_sq_sub_mul_sq_eq_of_card
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:30:02.026535+00:00
-- url     : https://prove2.me/theorems/d68d714f-57a7-5f0d-ad00-d2e05a7cda4b
-- title:
--   Fin Ring Norm: finite Ring sq sub mul sq eq of card
-- statement:
--   The Fin Ring Norm construction uses the finite Ring sq sub mul sq eq of card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRingNormFormSurjective.lean#L42-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRingNormFormSurjective.lean#L42-L101

import Mathlib
import Definitions.hex_61.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntRing
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingNormFormSurjective
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain GlobalTheory.TauNorm Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.FinRingNorm

theorem GlobalTheory.FinRingNorm.finiteRing_sq_sub_mul_sq_eq_of_card (n : ℕ) : ∀ (S : Type) [CommRing S] [Finite S], Nat.card S = n → IsUnit (2 : S) →
    ∀ d s : S, IsUnit d → IsUnit s → ∃ a b : S, a ^ 2 - d * b ^ 2 = s := by sorry
