-- Prove2me | Theorems.hex_5d.hex_a4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Model_abelian_restriction_eq_one_iff
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.Model.abelian_restriction_eq_one_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:36:39.935572+00:00
-- url     : https://prove2.me/theorems/5da40e6c-9a65-5cee-a55b-c544955a8d57
-- title:
--   Model: abelian restriction eq one iff
-- statement:
--   The Model construction uses the abelian restriction eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportBC.lean#L90-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportBC.lean#L90-L95

import Mathlib
import Definitions.hex_66.hex_15.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBB
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_a5.hex_13.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ValuativeRel Function
open scoped commutatorElement
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] {p : ℕ} [Fact p.Prime] (m : Model K p)
variable {m} {L : IntermediateField K (AlgebraicClosure K)} {L' : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.Model.abelian_restriction_eq_one_iff {φ} (hφ : m.IsGalIso φ) (h : m.Corr L L') (hL : IsFiniteAbelian K L)
    (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    abRestrict K L hL (toAb K g) = 1 ↔ φ g ∈ subG p m.K' L' := by sorry
