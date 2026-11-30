-- Prove2me | Theorems.hex_4b.hex_3d.Thm_GlobalTheory_T_closedImmersion_restrict_clopen_factorization
-- name    : GlobalTheory.T.closedImmersion_restrict_clopen_factorization
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:14:59.53822+00:00
-- url     : https://prove2.me/theorems/4b3d085b-39b2-47cf-88d6-ff9d47e356b2
-- title:
--   T: closed Immersion restrict clopen factorization
-- statement:
--   The T construction uses the closed Immersion restrict clopen factorization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedImmersionRestrictClopenFactorizationStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedImmersionRestrictClopenFactorizationStatement.lean#L7-L8

import Mathlib
import Definitions.hex_75.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedImmersionRestrictClopenFactorization
import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_b2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedImmersionRestrictClopenFactorizationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.closedImmersion_restrict_clopen_factorization : ∀ {X Z₁ : Scheme.{0}} (i : Z₁ ⟶ X), IsClosedImmersion i → ∀ (U : X.Opens), IsClosed (U : Set X) → ∃ (Z : Scheme.{0}) (j : Z ⟶ X), IsClosedImmersion j ∧ ∀ (T : Scheme.{0}) (g : T ⟶ X), ((∃ z : T ⟶ Z, z ≫ j = g) ↔ (∃ y : T ⟶ Z₁, y ≫ i = g) ∧ Set.range g.base ⊆ (U : Set X)) := by sorry
