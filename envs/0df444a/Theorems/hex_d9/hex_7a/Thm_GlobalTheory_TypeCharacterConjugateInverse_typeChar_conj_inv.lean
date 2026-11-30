-- Prove2me | Theorems.hex_d9.hex_7a.Thm_GlobalTheory_TypeCharacterConjugateInverse_typeChar_conj_inv
-- name    : GlobalTheory.TypeCharacterConjugateInverse.typeChar_conj_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:46:58.195158+00:00
-- url     : https://prove2.me/theorems/d97ab111-66c4-5367-a8c1-669b59d82a6c
-- title:
--   Type Character Conjugate Inverse: type Char conj inv
-- statement:
--   The Type Character Conjugate Inverse construction uses the type Char conj inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TypeCharacterConjugateInverse.lean#L40-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TypeCharacterConjugateInverse.lean#L40-L65

import Mathlib
import Definitions.hex_8e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCuspidalCharacterCoxeterTorusInvEqAtInverseStatement
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypeCharacterConjugateInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.TypeCharacterConjugateInverse

theorem GlobalTheory.TypeCharacterConjugateInverse.typeChar_conj_inv : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r : ℕ) (s : LevelCuspCharacters.SSParam p K r),
    (∀ x y : GL (Fin r) (ZMod p), IsConj x y → LevelCuspCharacters.typeChar s x = LevelCuspCharacters.typeChar s y) ∧
    ∀ x : GL (Fin r) (ZMod p),
      LevelCuspCharacters.typeChar (⟨s.1, fun c => (s.2 c)⁻¹⟩ : LevelCuspCharacters.SSParam p K r) x = LevelCuspCharacters.typeChar s x⁻¹ := by sorry
