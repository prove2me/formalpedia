-- Prove2me | Theorems.hex_a9.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_oldPart_mem_mcPts_badf83b340ea
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_oldPart_mem_mcPts_badf83b340ea
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:41:39.164569+00:00
-- url     : https://prove2.me/theorems/a9a81776-eda5-52d8-86e1-43920bd81273
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Graph Metric old Part mem mc Pts badf83b340ea: P2 M Ground Theory Heights  Heights Targets Lift Graph Metric old Part mem mc Pts badf83b340ea
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Graph Metric old Part mem mc Pts badf83b340ea construction uses the P2 M Ground Theory Heights  Heights Targets Lift Graph Metric old Part mem mc Pts badf83b340ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphMetric.lean#L83-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphMetric.lean#L83-L88

import Mathlib
import Definitions.hex_72.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftGraphMetric
import Definitions.hex_d2.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftGraphFactor
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_07.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphMetric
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.LiftGraphMetric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}
variable {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_oldPart_mem_mcPts_badf83b340ea {y : (Σ k, ι k) → Ω} {v : Fin r → Ω} {z : (Σ k, addIdx ι r k) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal (addBlock y v))) : basePart₂ z ∈ mcPts (mCoordIdeal y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftGraphMetric».«oldPart_mem_mcPts» := P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_oldPart_mem_mcPts_badf83b340ea
