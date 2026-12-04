-- Prove2me | Theorems.hex_61.hex_70.Thm_GlobalTheory_T_exists_algEquiv_fractionField_of_localRingOfVarietyPoint
-- name    : GlobalTheory.T.exists_algEquiv_fractionField_of_localRingOfVarietyPoint
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:27:40.085076+00:00
-- url     : https://prove2.me/theorems/61706ff4-3aed-58e4-969c-a84b1d0e23b9
-- title:
--   T: exists alg Equiv fraction Field of local Ring Of Variety Point
-- statement:
--   The T construction uses the exists alg Equiv fraction Field of local Ring Of Variety Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgEquivFractionFieldOfLocalRingOfVarietyPStatement.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgEquivFractionFieldOfLocalRingOfVarietyPStatement.lean#L13-L18

import Mathlib
import Definitions.hex_c8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgEquivFractionFieldOfLocalRingOfVarietyP
import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bd.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalization
import Definitions.hex_13.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgEquivFractionFieldOfLocalRingOfVarietyPStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_algEquiv_fractionField_of_localRingOfVarietyPoint : ∀ {K κ : Type} [Field K] [Field κ] [Algebra ℂ K] [Algebra ℂ κ]
  (R : Subring K) (π : R →+* κ), IsLocModel (algebraMap ℂ K) R →
  (∀ a (h : algebraMap ℂ K a ∈ R), π ⟨algebraMap ℂ K a, h⟩ = algebraMap ℂ κ a) →
  (∀ f : κ, ∃ a b : R, π b ≠ 0 ∧ f * π b = π a) → Function.Injective π →
  ∃ e : K ≃ₐ[ℂ] κ, ∀ r : R, e r = π r := by sorry
