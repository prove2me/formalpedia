-- Prove2me | Theorems.hex_58.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_generatesOn_liftCoords_98665f80cabd
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_generatesOn_liftCoords_98665f80cabd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:49:12.071675+00:00
-- url     : https://prove2.me/theorems/588e82f8-fd80-4055-9b44-a6d9ea10849d
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Block Graph generates On lift Coords 98665f80cabd: P2 M Ground Theory Heights  Heights Targets Lift Block Graph generates On lift Coords 98665f80cabd
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Block Graph generates On lift Coords 98665f80cabd construction uses the P2 M Ground Theory Heights  Heights Targets Lift Block Graph generates On lift Coords 98665f80cabd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockGraph.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockGraph.lean#L18-L24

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

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_generatesOn_liftCoords_98665f80cabd [Fintype K] {ι' : Type} [Fintype ι'] (y : (Σ k, ι k) → Ω) (n : K → ℤ) (x' : ι' → Ω)
    (h : KH.GeneratesOn y n x') : KH.GeneratesOn y n (liftCoords x') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftBlockGraph».«generatesOn_liftCoords» := P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_generatesOn_liftCoords_98665f80cabd
