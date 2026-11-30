-- Prove2me | Theorems.hex_d3.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_SliceCutChain_term_dom_01d39b2f64bd
-- name    : P2M_GroundTheory_Heights__Heights_SliceCutChain_term_dom_01d39b2f64bd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:35:27.133577+00:00
-- url     : https://prove2.me/theorems/d3a45ca6-6166-5876-bc93-a3fe07e46f09
-- title:
--   P2 M Ground Theory Heights  Heights Slice Cut Chain term dom 01d39b2f64bd: P2 M Ground Theory Heights  Heights Slice Cut Chain term dom 01d39b2f64bd
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Cut Chain term dom 01d39b2f64bd construction uses the P2 M Ground Theory Heights  Heights Slice Cut Chain term dom 01d39b2f64bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutChain.lean#L164-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutChain.lean#L164-L175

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

theorem P2M_GroundTheory_Heights__Heights_SliceCutChain_term_dom_01d39b2f64bd {X : Type*} (B : Set X) (band : X → Prop) (p q r : X → ℝ) (M m : ℝ) (x : X)
    (h0 : ¬ band x → r x = 0) (hB : band x → x ∈ B) (hr : band x → |r x| ≤ M) (hM : 0 ≤ M) :
    |(p x - q x) * r x * m| ≤ |p x * r x * m| + M * |B.indicator q x * m| := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceCutChain».«term_dom» := P2M_GroundTheory_Heights__Heights_SliceCutChain_term_dom_01d39b2f64bd
