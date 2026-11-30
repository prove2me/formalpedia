-- Prove2me | Theorems.hex_85.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_SliceCutChain_deriv_comp_cut_4967f592e14a
-- name    : P2M_GroundTheory_Heights__Heights_SliceCutChain_deriv_comp_cut_4967f592e14a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:36:26.269281+00:00
-- url     : https://prove2.me/theorems/85a227a5-d03f-5be4-90a1-95f1eadaae4f
-- title:
--   P2 M Ground Theory Heights  Heights Slice Cut Chain deriv comp cut 4967f592e14a: P2 M Ground Theory Heights  Heights Slice Cut Chain deriv comp cut 4967f592e14a
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Cut Chain deriv comp cut 4967f592e14a construction uses the P2 M Ground Theory Heights  Heights Slice Cut Chain deriv comp cut 4967f592e14a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutChain.lean#L54-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutChain.lean#L54-L64

import Mathlib
import Definitions.hex_a1.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutChain
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_ab.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PHessCCompPluri
import Definitions.hex_07.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLogLogCutHessDeriv
import Definitions.hex_17.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFibreBound
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_59.hex_aa.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsPiola
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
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
open GroundTheory.Heights₂.Heights.SliceCutChain

theorem P2M_GroundTheory_Heights__Heights_SliceCutChain_deriv_comp_cut_4967f592e14a (g : ℝ → ℝ) (hg : Differentiable ℝ g) (k : ℕ) :
    deriv (fun r : ℝ => g (2 - r / ((k : ℝ) + 1))) =
      fun r => -((k : ℝ) + 1)⁻¹ * deriv g (2 - r / ((k : ℝ) + 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceCutChain».«deriv_comp_cut» := P2M_GroundTheory_Heights__Heights_SliceCutChain_deriv_comp_cut_4967f592e14a
