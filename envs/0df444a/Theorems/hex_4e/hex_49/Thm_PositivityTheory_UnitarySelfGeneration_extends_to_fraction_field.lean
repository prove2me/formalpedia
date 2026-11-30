-- Prove2me | Theorems.hex_4e.hex_49.Thm_PositivityTheory_UnitarySelfGeneration_extends_to_fraction_field
-- name    : PositivityTheory.UnitarySelfGeneration.extends_to_fraction_field
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:43:23.034339+00:00
-- url     : https://prove2.me/theorems/4e49a54b-6082-4a9d-86b7-6d7175039200
-- title:
--   Unitary Self Generation: extends to fraction field
-- statement:
--   The Unitary Self Generation construction uses the extends to fraction field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ExtendsToFractionField.lean#L6-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ExtendsToFractionField.lean#L6-L54

import Mathlib
import Definitions.hex_b8.hex_be.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ExtendsToFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open PositivityTheory PositivityTheory.UnitarySelfGeneration

theorem PositivityTheory.UnitarySelfGeneration.extends_to_fraction_field : ∀ (O F L : Type) [CommRing O] [Field F] [CommRing L] (β : O →+* F) (θ : O →+* L), Subfield.closure (Set.range β) = ⊤ → (∀ b, β b ≠ 0 → IsUnit (θ b)) → (∀ a, β a = 0 → θ a = 0) → ∃ χ : F →+* L, χ.comp β = θ := by sorry
