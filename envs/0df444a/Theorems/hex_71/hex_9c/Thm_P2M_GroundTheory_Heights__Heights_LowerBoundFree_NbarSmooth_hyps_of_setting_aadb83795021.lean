-- Prove2me | Theorems.hex_71.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarSmooth_hyps_of_setting_aadb83795021
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarSmooth_hyps_of_setting_aadb83795021
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:36:56.539304+00:00
-- url     : https://prove2.me/theorems/719c39bd-2f3f-5af4-8abc-2adf83d88e52
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Nbar Smooth hyps of setting aadb83795021: P2 M Ground Theory Heights  Heights Lower Bound Free Nbar Smooth hyps of setting aadb83795021
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Nbar Smooth hyps of setting aadb83795021 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Nbar Smooth hyps of setting aadb83795021 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StNbarSmooth.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StNbarSmooth.lean#L26-L29

import Mathlib
import Definitions.hex_a2.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ChartVel
import Definitions.hex_8a.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StNbarSmooth
import Theorems.hex_b2.hex_62.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarChartSemipos_hyps_of_setting_aedb5ca6dffa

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm (levi)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarSmooth_hyps_of_setting_aadb83795021 (X : ComponentSetting D O Lt) :
    ∃ t : ℝ, 0 < t ∧ X.M.atlas.Smooth (X.S.regWeight t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«NbarSmooth».«hyps_of_setting» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarSmooth_hyps_of_setting_aadb83795021
