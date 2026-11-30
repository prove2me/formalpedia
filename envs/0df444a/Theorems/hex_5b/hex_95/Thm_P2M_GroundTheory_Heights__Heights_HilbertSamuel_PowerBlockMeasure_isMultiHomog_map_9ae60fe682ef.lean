-- Prove2me | Theorems.hex_5b.hex_95.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_isMultiHomog_map_9ae60fe682ef
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_isMultiHomog_map_9ae60fe682ef
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:10:00.825118+00:00
-- url     : https://prove2.me/theorems/5b95de94-4a83-5118-adbe-eaa62a0c4ec5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure is Multi Homog map 9ae60fe682ef: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure is Multi Homog map 9ae60f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure is Multi Homog map 9ae60fe682ef construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure is Multi Homog map 9ae60fe682ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMeasure.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMeasure.lean#L47-L49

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_isMultiHomog_map_9ae60fe682ef {F : MRing ι} {d : K → ℕ} (hF : IsMultiHomog F d) :
    IsMultiHomog (map (Int.castRingHom ℂ) F) d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMeasure».«isMultiHomog_map» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_isMultiHomog_map_9ae60fe682ef
