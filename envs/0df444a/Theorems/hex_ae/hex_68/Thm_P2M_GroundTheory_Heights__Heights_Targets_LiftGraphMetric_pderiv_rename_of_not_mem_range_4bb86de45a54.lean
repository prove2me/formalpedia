-- Prove2me | Theorems.hex_ae.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_pderiv_rename_of_not_mem_range_4bb86de45a54
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_pderiv_rename_of_not_mem_range_4bb86de45a54
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:41:39.547795+00:00
-- url     : https://prove2.me/theorems/ae684451-d849-555a-b512-de17358738d6
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Graph Metric pderiv rename of not mem range 4bb86de45a54: P2 M Ground Theory Heights  Heights Targets Lift Graph Metric pderiv rename of not mem range
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Graph Metric pderiv rename of not mem range 4bb86de45a54 construction uses the P2 M Ground Theory Heights  Heights Targets Lift Graph Metric pderiv rename of not mem range 4bb86de45a54 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphMetric.lean#L30-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphMetric.lean#L30-L40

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

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_pderiv_rename_of_not_mem_range_4bb86de45a54 {σ τ R : Type*} [CommSemiring R] {f : σ → τ} {t : τ}
    (ht : t ∉ Set.range f) (p : MvPolynomial σ R) : pderiv t (rename f p) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftGraphMetric».«pderiv_rename_of_not_mem_range» := P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_pderiv_rename_of_not_mem_range_4bb86de45a54
