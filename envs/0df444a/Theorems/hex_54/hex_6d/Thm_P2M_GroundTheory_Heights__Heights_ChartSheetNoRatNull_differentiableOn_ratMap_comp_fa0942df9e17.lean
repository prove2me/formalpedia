-- Prove2me | Theorems.hex_54.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_differentiableOn_ratMap_comp_fa0942df9e17
-- name    : P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_differentiableOn_ratMap_comp_fa0942df9e17
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:20:06.500493+00:00
-- url     : https://prove2.me/theorems/546d6601-f2d7-5c6b-b759-9266aafb8812
-- title:
--   P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null differentiable On rat Map comp fa0942df9e17: P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null differentiable On rat Map comp fa09
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null differentiable On rat Map comp fa0942df9e17 construction uses the P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null differentiable On rat Map comp fa0942df9e17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSheetNoRatNull.lean#L69-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSheetNoRatNull.lean#L69-L81

import Mathlib
import Definitions.hex_70.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartSheetNoRatNull
import Definitions.hex_33.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCriticalFibreInfinite
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_be.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartSheetNoRatNull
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
noncomputable section
open GroundTheory.Heights₂.Heights.ChartSheetNoRatNull
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_differentiableOn_ratMap_comp_fa0942df9e17 {U : Set (Fin d → ℂ)} {s : (Fin d → ℂ) → Fin n → ℂ}
    (p : Fin d → MvPolynomial (Fin n) ℂ) (q : MvPolynomial (Fin n) ℂ) (hsd : DifferentiableOn ℂ s U) :
    DifferentiableOn ℂ (fun w => RatChart.ratMap p q (s w)) (U ∩ s ⁻¹' {x | eval x q ≠ 0}) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartSheetNoRatNull».«differentiableOn_ratMap_comp» := P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_differentiableOn_ratMap_comp_fa0942df9e17
