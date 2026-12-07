-- Prove2me | Theorems.hex_a1.hex_bc.Thm_GlobalTheory_UnitaryRep_isSimpleOver_sup_of_minimal
-- name    : GlobalTheory.UnitaryRep.isSimpleOver_sup_of_minimal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:59:42.115801+00:00
-- url     : https://prove2.me/theorems/a1bcc464-e645-530b-a898-2e08e8a4feab
-- title:
--   Unitary Rep: is Simple Over sup of minimal
-- statement:
--   The Unitary Rep construction uses the is Simple Over sup of minimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormInvariantQuotientDefinite.lean#L102-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormInvariantQuotientDefinite.lean#L102-L138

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

theorem GlobalTheory.UnitaryRep.isSimpleOver_sup_of_minimal : ∀ {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] (ρ : G →* Module.End ℂ V)
    (B : V → V → ℂ) (D N Z : Submodule ℂ V),
    N ≤ D → (∀ g, ∀ x ∈ N, ρ g x ∈ N) → (∀ x ∈ D, B x x = 0 → x ∈ N) →
    Z ≤ D → (∀ g, ∀ x ∈ Z, ρ g x ∈ Z) → (∀ z ∈ Z, z ∈ N → B z z = 0) → (∃ z ∈ Z, B z z ≠ 0) →
    (∀ Z₁ : Submodule ℂ V, Z₁ ≤ Z → (∀ g, ∀ x ∈ Z₁, ρ g x ∈ Z₁) →
        (∀ z ∈ Z₁, B z z = 0) ∨ ∀ z ∈ Z, ∃ z₁ ∈ Z₁, B (z - z₁) (z - z₁) = 0) →
    GlobalTheory.ThKLocSS.IsSimpleOver (Set.range ρ) N (N ⊔ Z) := by sorry
