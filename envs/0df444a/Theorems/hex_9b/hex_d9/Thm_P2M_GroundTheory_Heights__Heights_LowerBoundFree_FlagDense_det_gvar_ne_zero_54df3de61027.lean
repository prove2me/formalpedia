-- Prove2me | Theorems.hex_9b.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_det_gvar_ne_zero_54df3de61027
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_det_gvar_ne_zero_54df3de61027
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:43:03.012464+00:00
-- url     : https://prove2.me/theorems/9bd9ea9d-d0b6-4664-9ed4-2916d7592cca
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense det gvar ne zero 54df3de61027: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense det gvar ne zero 54df3de61027
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense det gvar ne zero 54df3de61027 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense det gvar ne zero 54df3de61027 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagDense.lean#L112-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagDense.lean#L112-L127

import Mathlib
import Definitions.hex_23.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLine
import Definitions.hex_dc.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineMore
import Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
import Definitions.hex_aa.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineAlt
import Definitions.hex_ba.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineTer
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Definitions.hex_0b.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_MCoordIdealGenericPointEq
import Definitions.hex_8f.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagDense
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
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagDense

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_det_gvar_ne_zero_54df3de61027 {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (τ : Ψ) :
    (Matrix.of fun a p => (X (Sum.inr (τ, a, p)) : MvPolynomial (GV D) ℂ)).det ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagDense».«det_gvar_ne_zero» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_det_gvar_ne_zero_54df3de61027
