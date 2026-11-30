-- Prove2me | Theorems.hex_be.hex_88.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_rename_mem_mCoordIdeal_e94e5a73d0b6
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_rename_mem_mCoordIdeal_e94e5a73d0b6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:29:29.519152+00:00
-- url     : https://prove2.me/theorems/be88b741-cbcf-5c32-9e57-c6bf58023ee2
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Graph Metric rename mem m Coord Ideal e94e5a73d0b6: P2 M Ground Theory Heights  Heights Targets Lift Graph Metric rename mem m Coord Ideal e94e5a73d0b6
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Graph Metric rename mem m Coord Ideal e94e5a73d0b6 construction uses the P2 M Ground Theory Heights  Heights Targets Lift Graph Metric rename mem m Coord Ideal e94e5a73d0b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphMetric.lean#L69-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphMetric.lean#L69-L81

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

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_rename_mem_mCoordIdeal_e94e5a73d0b6 (y : (Σ k, ι k) → Ω) (v : Fin r → Ω) {f : MRing ι}
    (hf : f ∈ mCoordIdeal y) : rename (oldEmb r) f ∈ mCoordIdeal (addBlock y v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftGraphMetric».«rename_mem_mCoordIdeal» := P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_rename_mem_mCoordIdeal_e94e5a73d0b6
