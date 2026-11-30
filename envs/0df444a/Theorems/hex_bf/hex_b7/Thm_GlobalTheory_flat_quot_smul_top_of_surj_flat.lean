-- Prove2me | Theorems.hex_bf.hex_b7.Thm_GlobalTheory_flat_quot_smul_top_of_surj_flat
-- name    : GlobalTheory.flat_quot_smul_top_of_surj_flat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:26:53.61239+00:00
-- url     : https://prove2.me/theorems/bfb73e01-a191-4025-b6f2-2fd8e94ee604
-- title:
--   Global Theory: flat quot smul top of surj flat
-- statement:
--   The Global Theory construction uses the flat quot smul top of surj flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatQuotientSmulTopOfSurjectiveFlat.lean#L6-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatQuotientSmulTopOfSurjectiveFlat.lean#L6-L53

import Mathlib
import Definitions.hex_a9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatQuotientSmulTopOfSurjectiveFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GlobalTheory

theorem GlobalTheory.flat_quot_smul_top_of_surj_flat :
    ∀ (P R₁ B B₁ : Type) [CommRing P] [CommRing R₁] [CommRing B] [CommRing B₁] [Algebra P B]
      (f₁ : P →+* R₁) (a₁ : R₁ →+* B₁) (c₁ : B →+* B₁), Function.Surjective f₁ →
      Function.Surjective c₁ → c₁.comp (algebraMap P B) = a₁.comp f₁ →
      RingHom.ker c₁ = (RingHom.ker f₁).map (algebraMap P B) → a₁.Flat →
      Module.Flat (P ⧸ RingHom.ker f₁) (B ⧸ (RingHom.ker f₁ • ⊤ : Submodule P B)) := by sorry
