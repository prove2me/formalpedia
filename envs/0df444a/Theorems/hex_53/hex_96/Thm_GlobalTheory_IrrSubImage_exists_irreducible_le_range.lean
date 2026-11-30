-- Prove2me | Theorems.hex_53.hex_96.Thm_GlobalTheory_IrrSubImage_exists_irreducible_le_range
-- name    : GlobalTheory.IrrSubImage.exists_irreducible_le_range
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:41:29.386391+00:00
-- url     : https://prove2.me/theorems/53965301-2180-434c-8630-0eeea8c5e1c0
-- title:
--   Irr Sub Image: exists irreducible le range
-- statement:
--   The Irr Sub Image construction uses the exists irreducible le range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubquotientSemisimpleRestriction.lean#L200-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubquotientSemisimpleRestriction.lean#L200-L265

import Mathlib
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_03.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientSemisimpleRestriction
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory GlobalTheory.IrrSubImage
variable {k H V Y Q : Type} [Field k] [Group H] [AddCommGroup V] [Module k V] [AddCommGroup Y]
  [Module k Y] [AddCommGroup Q] [Module k Q]

theorem GlobalTheory.IrrSubImage.exists_irreducible_le_range : ∀ (L H : Type) [Group L] [Group H] (s : H →* L) (X : Type)
    [AddCommGroup X] [Module ℂ X] (σ : Representation ℂ L X), GlobalTheory.SmGL.HasFiniteLength σ →
    (∀ (Z : Type) [AddCommGroup Z] [Module ℂ Z] (τ : Representation ℂ L Z), GlobalTheory.SmGL.IsSubquotient τ σ →
      τ.IsIrreducible → Representation.IsSemisimpleRepresentation (τ.comp s)) →
    ∀ (S : Subrepresentation (σ.comp s)) (Y : Type) [AddCommGroup Y] [Module ℂ Y]
      (η : Representation ℂ H Y) (F : S.toRepresentation.IntertwiningMap η), F ≠ 0 →
      ∃ R : Subrepresentation η, R.toRepresentation.IsIrreducible ∧
        R.toSubmodule ≤ LinearMap.range F.toLinearMap := by sorry
