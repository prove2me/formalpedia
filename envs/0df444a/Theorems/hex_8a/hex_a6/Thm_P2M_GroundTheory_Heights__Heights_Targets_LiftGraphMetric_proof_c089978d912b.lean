-- Prove2me | Theorems.hex_8a.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_proof_c089978d912b
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_proof_c089978d912b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:42:10.0476+00:00
-- url     : https://prove2.me/theorems/8aa663a1-1f24-5ae1-a4fc-ddba432a661c
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Graph Metric proof c089978d912b: P2 M Ground Theory Heights  Heights Targets Lift Graph Metric proof c089978d912b
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Graph Metric proof c089978d912b construction uses the P2 M Ground Theory Heights  Heights Targets Lift Graph Metric proof c089978d912b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphMetric.lean#L127-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphMetric.lean#L127-L272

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

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_proof_c089978d912b (hF : LiftGraphFactor.Statement) : LiftGraphMetric.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftGraphMetric».«proof» := P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_proof_c089978d912b
