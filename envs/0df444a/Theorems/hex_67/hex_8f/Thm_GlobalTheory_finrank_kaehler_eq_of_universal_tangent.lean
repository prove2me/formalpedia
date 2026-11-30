-- Prove2me | Theorems.hex_67.hex_8f.Thm_GlobalTheory_finrank_kaehler_eq_of_universal_tangent
-- name    : GlobalTheory.finrank_kaehler_eq_of_universal_tangent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:28:02.45902+00:00
-- url     : https://prove2.me/theorems/678feb54-6a3c-564f-abf3-b2ddea30baa9
-- title:
--   Global Theory: finrank kaehler eq of universal tangent
-- statement:
--   The Global Theory construction uses the finrank kaehler eq of universal tangent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankKaehlerEqOfUniversalTangent.lean#L7-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankKaehlerEqOfUniversalTangent.lean#L7-L106

import Mathlib
import Definitions.hex_83.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKaehlerEqOfUniversalTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TrivSqZeroExt
open GlobalTheory

theorem GlobalTheory.finrank_kaehler_eq_of_universal_tangent :
    ∀ (R A k : Type) [CommRing R] [CommRing A] [Algebra R A] [Field k] (n d : ℕ)
    [Module.Free A (Ω[A⁄R])] [Module.Finite A (Ω[A⁄R])], Module.finrank A (Ω[A⁄R]) = n →
    ∀ (φ : A →+* k) (ψ : A →+* TrivSqZeroExt k (Fin d → k)),
    (TrivSqZeroExt.fstHom k k (Fin d → k)).toRingHom.comp ψ = φ →
    ψ.comp (algebraMap R A) = (algebraMap k (TrivSqZeroExt k (Fin d → k))).comp (φ.comp (algebraMap R A)) →
    (∀ v : A →+* DualNumber k, (TrivSqZeroExt.fstHom k k k).toRingHom.comp v = φ →
      v.comp (algebraMap R A) = (algebraMap k (DualNumber k)).comp (φ.comp (algebraMap R A)) →
      ∃! c : (Fin d → k) →ₗ[k] k, v = (TrivSqZeroExt.map c).toRingHom.comp ψ) → d = n := by sorry
