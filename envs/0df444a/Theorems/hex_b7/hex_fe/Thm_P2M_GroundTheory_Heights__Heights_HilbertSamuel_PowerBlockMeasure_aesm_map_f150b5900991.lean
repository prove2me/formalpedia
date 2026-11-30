-- Prove2me | Theorems.hex_b7.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_aesm_map_f150b5900991
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_aesm_map_f150b5900991
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:10:17.932441+00:00
-- url     : https://prove2.me/theorems/b7fe2893-1180-57ef-b5d3-a44e7b51d339
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure aesm map f150b5900991: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure aesm map f150b5900991
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure aesm map f150b5900991 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure aesm map f150b5900991 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMeasure.lean#L201-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMeasure.lean#L201-L214

import Mathlib
import Definitions.hex_fb.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockMeasure
import Definitions.hex_5f.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockPointNorm
import Definitions.hex_0e.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockOldPartSurj
import Definitions.hex_13.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPrimeZariskiDense
import Definitions.hex_7b.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ENNReal
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMeasure

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_aesm_map_f150b5900991 {α V : Type*} [MeasurableSpace α] [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
    {μ : Measure α} {h : α → V} (hh : Measurable h) {T : Set V} (hT : MeasurableSet T) (hhT : ∀ x, h x ∈ T)
    {g : V → ℝ} (hg : ContinuousOn g T) : AEStronglyMeasurable g (μ.map h) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMeasure».«aesm_map» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_aesm_map_f150b5900991
