-- Prove2me | Theorems.hex_87.hex_0d.Thm_GlobalTheory_UnitaryRep_fixed_projection_nonradical
-- name    : GlobalTheory.UnitaryRep.fixed_projection_nonradical
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:59:12.596952+00:00
-- url     : https://prove2.me/theorems/870dd1fa-3181-5968-85a4-2d91df183713
-- title:
--   Unitary Rep: fixed projection nonradical
-- statement:
--   The Unitary Rep construction uses the fixed projection nonradical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormInvariantQuotientDefinite.lean#L48-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormInvariantQuotientDefinite.lean#L48-L100

import Mathlib
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_49.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormOrthogonalDecompositionStatement
import Definitions.hex_b4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrbitOrthogonalComplementStatement
import Definitions.hex_84.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianInvariantFormOrthogonalSplitStatement
import Definitions.hex_78.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormInvariantQuotientDefinite
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Topology
open GlobalTheory GlobalTheory.UnitaryRep

theorem GlobalTheory.UnitaryRep.fixed_projection_nonradical : ∀ {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] (ρ : G →* Module.End ℂ V)
    (B : V → V → ℂ) (D : Submodule ℂ V),
    (∀ g, ∀ x ∈ D, ρ g x ∈ D) →
    (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, B (x + y) z = B x z + B y z) →
    (∀ c : ℂ, ∀ x ∈ D, ∀ y ∈ D, B (c • x) y = c * B x y) →
    (∀ x ∈ D, ∀ y ∈ D, B y x = starRingEnd ℂ (B x y)) →
    (∀ g, ∀ x ∈ D, ∀ y ∈ D, B (ρ g x) (ρ g y) = B x y) →
    (∀ x ∈ D, B x x = 0 → ∀ y ∈ D, B y x = 0) →
    ∀ x₀ ∈ D, ∀ Z : Submodule ℂ V, Z ≤ Submodule.span ℂ (Set.range fun g => ρ g x₀) →
    (∀ g, ∀ x ∈ Z, ρ g x ∈ Z) → ∀ a ∈ Z, (∀ y ∈ Z, B y (x₀ - a) = 0) →
    (∃ z ∈ Z, B z z ≠ 0) → B a a ≠ 0 := by sorry
