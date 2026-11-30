-- Prove2me | Theorems.hex_95.hex_65.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_oldEmb_injective_d8e5ee262fd7
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_oldEmb_injective_d8e5ee262fd7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:42:09.905399+00:00
-- url     : https://prove2.me/theorems/95653c24-52c8-5267-a149-4b3aa9a92c95
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Graph Metric old Emb injective d8e5ee262fd7: P2 M Ground Theory Heights  Heights Targets Lift Graph Metric old Emb injective d8e5ee262fd7
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Graph Metric old Emb injective d8e5ee262fd7 construction uses the P2 M Ground Theory Heights  Heights Targets Lift Graph Metric old Emb injective d8e5ee262fd7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphMetric.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphMetric.lean#L46-L52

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

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_oldEmb_injective_d8e5ee262fd7 : Function.Injective (oldEmb (ι := ι) r) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftGraphMetric».«oldEmb_injective» := P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_oldEmb_injective_d8e5ee262fd7
