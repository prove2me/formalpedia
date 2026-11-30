-- Prove2me | Theorems.hex_d3.hex_00.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_dim_eq_7bf3efebc1dc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_dim_eq_7bf3efebc1dc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:14:29.672662+00:00
-- url     : https://prove2.me/theorems/d3006d84-2f08-5625-a1e1-b27bda41aa48
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Coord Arith Of Fn Field dim eq 7bf3efebc1dc: P2 M Ground Theory Heights  Heights Hilbert Samuel Coord Arith Of Fn Field dim eq 7bf3efebc1dc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Coord Arith Of Fn Field dim eq 7bf3efebc1dc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Coord Arith Of Fn Field dim eq 7bf3efebc1dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PCoordArithOfFnField.lean#L37-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PCoordArithOfFnField.lean#L37-L51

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_dim_eq_7bf3efebc1dc (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    ringKrullDim (MRing ι ⧸ mCoordIdeal y) =
      (((Algebra.trdeg ℤ (blockFnField y)).toENat + Fintype.card K + 1 : ℕ∞) : WithBot ℕ∞) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«CoordArithOfFnField».«dim_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_dim_eq_7bf3efebc1dc
