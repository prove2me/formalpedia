-- Prove2me | Theorems.hex_6e.hex_83.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_integral_abs_w__5133e4aa451d
-- name    : P2M_GroundTheory_Heights__Heights_SliceCutDecay_integral_abs_w__5133e4aa451d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:35:53.646033+00:00
-- url     : https://prove2.me/theorems/6e8319ec-688b-5bb0-b18e-97c7d01ed705
-- title:
--   P2 M Ground Theory Heights  Heights Slice Cut Decay integral abs w  5133e4aa451d: P2 M Ground Theory Heights  Heights Slice Cut Decay integral abs w  5133e4aa451d
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Cut Decay integral abs w  5133e4aa451d construction uses the P2 M Ground Theory Heights  Heights Slice Cut Decay integral abs w  5133e4aa451d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutDecay.lean#L167-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutDecay.lean#L167-L174

import Mathlib
import Definitions.hex_fd.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutDecay
import Definitions.hex_04.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StMaDensChain
import Definitions.hex_cc.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSet
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_d9.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensLeibniz
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_b5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StokesOffDiscriminantWindow
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_7e.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutDecay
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceCutDecay

theorem P2M_GroundTheory_Heights__Heights_SliceCutDecay_integral_abs_w__5133e4aa451d {c : ℝ} (hc : 0 < c) :
    ∫ u, |w₂ c u| = (∫ w, |deriv (deriv Real.smoothTransition) w|) / c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceCutDecay».«integral_abs_w₂» := P2M_GroundTheory_Heights__Heights_SliceCutDecay_integral_abs_w__5133e4aa451d
