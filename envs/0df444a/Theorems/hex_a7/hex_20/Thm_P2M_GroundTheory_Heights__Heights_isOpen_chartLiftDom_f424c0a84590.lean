-- Prove2me | Theorems.hex_a7.hex_20.Thm_P2M_GroundTheory_Heights__Heights_isOpen_chartLiftDom_f424c0a84590
-- name    : P2M_GroundTheory_Heights__Heights_isOpen_chartLiftDom_f424c0a84590
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T01:11:19.996243+00:00
-- url     : https://prove2.me/theorems/a7204cd5-c841-4678-9f49-bd5884be1e69
-- title:
--   P2 M Ground Theory Heights  Heights is Open chart Lift Dom f424c0a84590: P2 M Ground Theory Heights  Heights is Open chart Lift Dom f424c0a84590
-- statement:
--   The P2 M Ground Theory Heights  Heights is Open chart Lift Dom f424c0a84590 construction uses the P2 M Ground Theory Heights  Heights is Open chart Lift Dom f424c0a84590 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/SegreChartProjObjects.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/SegreChartProjObjects.lean#L45-L47

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e7.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsCurrent
import Definitions.hex_9d.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreChartObjects
import Definitions.hex_6e.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreChartProjObjects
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsSmoothHerm pot segre)
open ComplexSets Matrix
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_isOpen_chartLiftDom_f424c0a84590 {m : ℕ} (σ : Fin m ≃ ((k : K) → ι k)) (i : (k : K) → ι k) :
    IsOpen (chartLiftDom σ i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«isOpen_chartLiftDom» := P2M_GroundTheory_Heights__Heights_isOpen_chartLiftDom_f424c0a84590
