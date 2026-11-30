-- Prove2me | Theorems.hex_d3.hex_f1.Thm_GlobalTheory_IrrSubImage_exists_atom_of_semisimple
-- name    : GlobalTheory.IrrSubImage.exists_atom_of_semisimple
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:41:42.36515+00:00
-- url     : https://prove2.me/theorems/d3f15ab3-19cc-46ec-a381-22dc8df92b8d
-- title:
--   Irr Sub Image: exists atom of semisimple
-- statement:
--   The Irr Sub Image construction uses the exists atom of semisimple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubquotientSemisimpleRestriction.lean#L99-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubquotientSemisimpleRestriction.lean#L99-L134

import Mathlib
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_03.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientSemisimpleRestriction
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

theorem GlobalTheory.IrrSubImage.exists_atom_of_semisimple {ρ : Representation k H V} {η : Representation k H Y}
    {τ : Representation k H Q} (hss : τ.IsSemisimpleRepresentation) (F : ρ.IntertwiningMap η)
    (q : ρ.IntertwiningMap τ) (hker : ∀ x, q x = 0 → F x = 0) (hF : F ≠ 0) :
    ∃ A : Subrepresentation τ, IsAtom A ∧ ∃ x₀, q x₀ ∈ A.toSubmodule ∧ F x₀ ≠ 0 := by sorry
