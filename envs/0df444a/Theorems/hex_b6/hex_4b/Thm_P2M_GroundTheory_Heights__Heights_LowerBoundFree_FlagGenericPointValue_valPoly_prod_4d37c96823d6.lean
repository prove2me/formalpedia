-- Prove2me | Theorems.hex_b6.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_prod_4d37c96823d6
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_prod_4d37c96823d6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:51:22.402412+00:00
-- url     : https://prove2.me/theorems/b64bdbe0-5a0d-45e2-b5e5-e0c2e640dc77
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value val Poly prod 4d37c96823d6: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value val Poly prod 4d
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value val Poly prod 4d37c96823d6 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value val Poly prod 4d37c96823d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagGenPtValue.lean#L77-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagGenPtValue.lean#L77-L85

import Mathlib
import Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
import Definitions.hex_59.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagGenPtValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointValue
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
variable {σ : Type}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_prod_4d37c96823d6 {α : Type*} (s : Finset α) {A : α → MvPolynomial σ Ω} {B : α → MvPolynomial σ ℂ}
    (h : ∀ a ∈ s, ValPoly y z (A a) (B a)) : ValPoly y z (∏ a ∈ s, A a) (∏ a ∈ s, B a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagGenericPointValue».«valPoly_prod» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_prod_4d37c96823d6
