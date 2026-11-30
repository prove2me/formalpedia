-- Prove2me | Theorems.hex_b4.hex_90.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_mul_mem_of_sup_fc58f75fb6b3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_mul_mem_of_sup_fc58f75fb6b3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:25:33.066139+00:00
-- url     : https://prove2.me/theorems/b4902f7e-a693-54d5-a8aa-276183bd991a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div mul mem of sup fc58f75fb6b3: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div mul mem of sup fc58f75fb6b3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div mul mem of sup fc58f75fb6b3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div mul mem of sup fc58f75fb6b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockHorizDiv.lean#L90-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockHorizDiv.lean#L90-L96

import Mathlib
import Definitions.hex_c5.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCoeffCycle
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
import Definitions.hex_46.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockHorizDiv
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockHorizDiv
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_mul_mem_of_sup_fc58f75fb6b3 {R : Type*} [CommRing R] {P J : Ideal R} {s t : R} (hP : P ≤ J) (hs : t * s ∈ J) :
    ∀ a ∈ P ⊔ Ideal.span {s}, t * a ∈ J := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockHorizDiv».«mul_mem_of_sup» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_mul_mem_of_sup_fc58f75fb6b3
