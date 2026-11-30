-- Prove2me | Theorems.hex_86.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_SliceFormMass_measurable_of_continuousOn_ne_zero_e08ad5a598d0
-- name    : P2M_GroundTheory_Heights__Heights_SliceFormMass_measurable_of_continuousOn_ne_zero_e08ad5a598d0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:38:21.068339+00:00
-- url     : https://prove2.me/theorems/86f11ced-3a60-4c09-b990-675f54150363
-- title:
--   P2 M Ground Theory Heights  Heights Slice Form Mass measurable of continuous On ne zero e08ad5a598d0: P2 M Ground Theory Heights  Heights Slice Form Mass measurable of continuous On ne zero e08ad5a598
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Form Mass measurable of continuous On ne zero e08ad5a598d0 construction uses the P2 M Ground Theory Heights  Heights Slice Form Mass measurable of continuous On ne zero e08ad5a598d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceFormMass.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceFormMass.lean#L34-L42

import Mathlib
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_2c.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceFormMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix ComplexSets
open scoped ContDiff
open GroundTheory.Heights₂.Heights.SliceFormMass

theorem P2M_GroundTheory_Heights__Heights_SliceFormMass_measurable_of_continuousOn_ne_zero_e08ad5a598d0 {n : ℕ} {f : (Fin n → ℂ) → ℝ}
    (hfc : ContinuousOn f {x | x ≠ 0}) : Measurable f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceFormMass».«measurable_of_continuousOn_ne_zero» := P2M_GroundTheory_Heights__Heights_SliceFormMass_measurable_of_continuousOn_ne_zero_e08ad5a598d0
