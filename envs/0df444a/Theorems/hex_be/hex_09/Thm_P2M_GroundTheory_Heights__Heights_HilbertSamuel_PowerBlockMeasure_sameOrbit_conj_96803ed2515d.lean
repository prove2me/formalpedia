-- Prove2me | Theorems.hex_be.hex_09.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_sameOrbit_conj_96803ed2515d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_sameOrbit_conj_96803ed2515d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:10:02.072362+00:00
-- url     : https://prove2.me/theorems/be09e837-0bc5-5e1f-b654-176515fb01b5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure same Orbit conj 96803ed2515d: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure same Orbit conj 96803ed2515d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure same Orbit conj 96803ed2515d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure same Orbit conj 96803ed2515d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMeasure.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMeasure.lean#L66-L70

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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_sameOrbit_conj_96803ed2515d {z z' : (Σ k, ι k) → ℂ} (h : SameOrbit z z') : SameOrbit (conjPt z) (conjPt z') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMeasure».«sameOrbit_conj» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_sameOrbit_conj_96803ed2515d
