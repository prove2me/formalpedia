-- Prove2me | Theorems.hex_5f.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_integral_comp_aff_776c5b4f41af
-- name    : P2M_GroundTheory_Heights__Heights_SliceCutDecay_integral_comp_aff_776c5b4f41af
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:18:51.930056+00:00
-- url     : https://prove2.me/theorems/5fa67d85-2db0-5fed-93a9-6db4b1764afc
-- title:
--   P2 M Ground Theory Heights  Heights Slice Cut Decay integral comp aff 776c5b4f41af: P2 M Ground Theory Heights  Heights Slice Cut Decay integral comp aff 776c5b4f41af
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Cut Decay integral comp aff 776c5b4f41af construction uses the P2 M Ground Theory Heights  Heights Slice Cut Decay integral comp aff 776c5b4f41af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutDecay.lean#L83-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutDecay.lean#L83-L87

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

theorem P2M_GroundTheory_Heights__Heights_SliceCutDecay_integral_comp_aff_776c5b4f41af (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ u, f (2 - u / c) = c * ∫ w, f w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceCutDecay».«integral_comp_aff» := P2M_GroundTheory_Heights__Heights_SliceCutDecay_integral_comp_aff_776c5b4f41af
