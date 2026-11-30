-- Prove2me | Theorems.hex_81.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_isMultiHomogIdeal_top_d3ffd2d73aac
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_isMultiHomogIdeal_top_d3ffd2d73aac
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:46:26.759472+00:00
-- url     : https://prove2.me/theorems/81b0109c-237a-5d59-a277-9b24a552d989
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Block Graph is Multi Homog Ideal top d3ffd2d73aac: P2 M Ground Theory Heights  Heights Targets Lift Block Graph is Multi Homog Ideal top d3ffd2d73aac
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Block Graph is Multi Homog Ideal top d3ffd2d73aac construction uses the P2 M Ground Theory Heights  Heights Targets Lift Block Graph is Multi Homog Ideal top d3ffd2d73aac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockGraph.lean#L151-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockGraph.lean#L151-L153

import Mathlib
import Definitions.hex_fd.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftBlockDatum
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_68.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_LiftBlockGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.LiftBlockGraph
variable {K : Type} {ι : K → Type} {Ω : Type} [Field Ω]
variable [CharZero Ω] [Fintype K] [∀ k, Fintype (ι k)]
omit [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_isMultiHomogIdeal_top_d3ffd2d73aac : IsMultiHomogIdeal (⊤ : Ideal (MRing ι)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftBlockGraph».«isMultiHomogIdeal_top» := P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_isMultiHomogIdeal_top_d3ffd2d73aac
