-- Prove2me | Theorems.hex_69.hex_67.Thm_P2M_GroundTheory_Heights__Heights_SliceBoundaryBound_levi_log_dualNorm_comp_nonneg_b52dfd68c79e
-- name    : P2M_GroundTheory_Heights__Heights_SliceBoundaryBound_levi_log_dualNorm_comp_nonneg_b52dfd68c79e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:37:02.491131+00:00
-- url     : https://prove2.me/theorems/69677b69-9b9c-53d8-9eb6-04d434516790
-- title:
--   P2 M Ground Theory Heights  Heights Slice Boundary Bound levi log dual Norm comp nonneg b52dfd68c79e: P2 M Ground Theory Heights  Heights Slice Boundary Bound levi log dual Norm comp nonneg b52dfd68c7
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Boundary Bound levi log dual Norm comp nonneg b52dfd68c79e construction uses the P2 M Ground Theory Heights  Heights Slice Boundary Bound levi log dual Norm comp nonneg b52dfd68c79e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBoundaryBound.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBoundaryBound.lean#L24-L40

import Mathlib
import Definitions.hex_f6.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBoundaryBound
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_d9.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensLeibniz
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_d8.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntSymm
import Definitions.hex_9d.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConeChartGram
import Definitions.hex_24.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetLogNormDens
import Definitions.hex_67.hex_48.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsAlg
import Definitions.hex_06.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBoundaryBound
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
open GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi CutOffBoundaryBound
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceBoundaryBound

theorem P2M_GroundTheory_Heights__Heights_SliceBoundaryBound_levi_log_dualNorm_comp_nonneg_b52dfd68c79e {n D : ℕ} (h : HermNorm n) {τ : (Fin D → ℂ) → Fin n → ℂ}
    {z : Fin D → ℂ} (hτ : AnalyticAt ℂ τ z) (hz : τ z ≠ 0) (ξ : Fin D → ℂ) :
    0 ≤ levi ((fun x => Real.log (h.dualNorm x)) ∘ τ) z ξ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceBoundaryBound».«levi_log_dualNorm_comp_nonneg» := P2M_GroundTheory_Heights__Heights_SliceBoundaryBound_levi_log_dualNorm_comp_nonneg_b52dfd68c79e
