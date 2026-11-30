-- Prove2me | Theorems.hex_bd.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_ratioField_eq_4cc8e94accba
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_ratioField_eq_4cc8e94accba
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:16:45.972213+00:00
-- url     : https://prove2.me/theorems/bda552a2-8cff-4302-834f-1a6da9f34eea
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Coord Arith Of Fn Field ratio Field eq 4cc8e94accba: P2 M Ground Theory Heights  Heights Hilbert Samuel Coord Arith Of Fn Field ratio Field eq 4cc8e9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Coord Arith Of Fn Field ratio Field eq 4cc8e94accba construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Coord Arith Of Fn Field ratio Field eq 4cc8e94accba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PCoordArithOfFnField.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PCoordArithOfFnField.lean#L20-L35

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
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_ratioField_eq_4cc8e94accba (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    ratioField y c = blockFnField y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«CoordArithOfFnField».«ratioField_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_ratioField_eq_4cc8e94accba
