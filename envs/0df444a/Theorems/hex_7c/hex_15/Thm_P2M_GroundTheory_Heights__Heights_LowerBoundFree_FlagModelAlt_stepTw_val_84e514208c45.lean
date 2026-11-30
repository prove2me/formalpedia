-- Prove2me | Theorems.hex_7c.hex_15.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_stepTw_val_84e514208c45
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_stepTw_val_84e514208c45
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:18:03.209173+00:00
-- url     : https://prove2.me/theorems/7c15fc2e-45ab-4596-9fcf-d916db664df8
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Model Alt step Tw val 84e514208c45: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Model Alt step Tw val 84e514208c45
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Model Alt step Tw val 84e514208c45 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Model Alt step Tw val 84e514208c45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/VarMapInjective.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/VarMapInjective.lean#L22-L22

import Mathlib
import Definitions.hex_b6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine
import Definitions.hex_0c.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_FlagLine
import Definitions.hex_38.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_VarMapInjective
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagModelAlt
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_stepTw_val_84e514208c45 {N : ℕ} (i : Fin (N - 1)) : ((stepTw i : Fin N) : ℕ) = i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagModelAlt».«stepTw_val» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_stepTw_val_84e514208c45

attribute [defeq] P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_stepTw_val_84e514208c45
