-- Prove2me | Theorems.hex_a5.hex_87.Thm_GlobalTheory_T_exists_factor_closedImmersion_of_affine_points
-- name    : GlobalTheory.T.exists_factor_closedImmersion_of_affine_points
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:18:53.692888+00:00
-- url     : https://prove2.me/theorems/a587f401-47f2-5887-976f-1f431b93c8ab
-- title:
--   T: exists factor closed Immersion of affine points
-- statement:
--   The T construction uses the exists factor closed Immersion of affine points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorClosedImmersionOfAffinePointsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorClosedImmersionOfAffinePointsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorClosedImmersionOfAffinePoints
import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorClosedImmersionOfAffinePointsStatement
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

theorem GlobalTheory.T.exists_factor_closedImmersion_of_affine_points : ∀ {X Z T : Scheme.{0}} (i : Z ⟶ X), IsClosedImmersion i → ∀ (g : T ⟶ X), (∀ (R' : Type) [CommRing R'] (x : Sp R' ⟶ T), ∃ y : Sp R' ⟶ Z, y ≫ i = x ≫ g) → ∃ z : T ⟶ Z, z ≫ i = g := by sorry
