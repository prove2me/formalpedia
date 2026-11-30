-- Prove2me | Theorems.hex_a5.hex_aa.Thm_GlobalTheory_HomCount_nonempty_equiv_of_card_hom
-- name    : GlobalTheory.HomCount.nonempty_equiv_of_card_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:17:23.629138+00:00
-- url     : https://prove2.me/theorems/a5aac990-4af2-5502-a068-c854c5532e15
-- title:
--   Hom Count: nonempty equiv of card hom
-- statement:
--   The Hom Count construction uses the nonempty equiv of card hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyEquivOfCardHom.lean#L68-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyEquivOfCardHom.lean#L68-L84

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fa.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyEquivOfCardHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.HomCount

theorem GlobalTheory.HomCount.nonempty_equiv_of_card_hom :
    ∀ (R : Type) [Ring R] (M N : Type) [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup N] [Module R N] [Finite N], (∀ (X : Type) [AddCommGroup X] [Module R X] [Finite X], Nat.card (X →ₗ[R] M) = Nat.card (X →ₗ[R] N)) → Nonempty (M ≃ₗ[R] N) := by sorry
