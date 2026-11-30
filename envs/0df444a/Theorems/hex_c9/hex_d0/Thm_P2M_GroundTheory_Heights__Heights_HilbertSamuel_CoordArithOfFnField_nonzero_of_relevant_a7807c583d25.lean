-- Prove2me | Theorems.hex_c9.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_nonzero_of_relevant_a7807c583d25
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_nonzero_of_relevant_a7807c583d25
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:23:43.323449+00:00
-- url     : https://prove2.me/theorems/c9d02562-f4f0-4277-bb1a-c80ec6848100
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Coord Arith Of Fn Field nonzero of relevant a7807c583d25: P2 M Ground Theory Heights  Heights Hilbert Samuel Coord Arith Of Fn Field nonzero of relev
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Coord Arith Of Fn Field nonzero of relevant a7807c583d25 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Coord Arith Of Fn Field nonzero of relevant a7807c583d25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PCoordArithOfFnField.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PCoordArithOfFnField.lean#L55-L59

import Mathlib
import Definitions.hex_71.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCoordArithOfFnField
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 GroundTheory.Heights₂.Heights.CoordinateConeArithVar
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.CoordArithOfFnField
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
omit [Fintype K] [∀ k, Fintype (ι k)] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_nonzero_of_relevant_a7807c583d25 (y : (Σ k, ι k) → Ω) (h : IsRelevant (mCoordIdeal y)) :
    ∃ c : ∀ k, ι k, ∀ k, y ⟨k, c k⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«CoordArithOfFnField».«nonzero_of_relevant» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_nonzero_of_relevant_a7807c583d25
