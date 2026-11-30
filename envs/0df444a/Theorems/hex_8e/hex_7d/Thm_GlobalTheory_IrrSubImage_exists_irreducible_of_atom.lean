-- Prove2me | Theorems.hex_8e.hex_7d.Thm_GlobalTheory_IrrSubImage_exists_irreducible_of_atom
-- name    : GlobalTheory.IrrSubImage.exists_irreducible_of_atom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:40:07.201187+00:00
-- url     : https://prove2.me/theorems/8e7d1def-e8c4-5ec1-9f7e-e94a24db2505
-- title:
--   Irr Sub Image: exists irreducible of atom
-- statement:
--   The Irr Sub Image construction uses the exists irreducible of atom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubquotientSemisimpleRestriction.lean#L47-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubquotientSemisimpleRestriction.lean#L47-L97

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

theorem GlobalTheory.IrrSubImage.exists_irreducible_of_atom {ρ : Representation k H V} {η : Representation k H Y}
    {τ : Representation k H Q} (F : ρ.IntertwiningMap η) (q : ρ.IntertwiningMap τ)
    (hker : ∀ x, q x = 0 → F x = 0) (A : Subrepresentation τ) (hA : IsAtom A)
    (x₀ : V) (hx₀ : q x₀ ∈ A.toSubmodule) (hF : F x₀ ≠ 0) :
    ∃ R : Subrepresentation η, R.toRepresentation.IsIrreducible ∧
      R.toSubmodule ≤ LinearMap.range F.toLinearMap := by sorry
