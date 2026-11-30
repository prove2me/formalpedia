-- Prove2me | Theorems.hex_c6.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_isOpen_dom_3785c1c9bd0c
-- name    : P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_isOpen_dom_3785c1c9bd0c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:12:34.393987+00:00
-- url     : https://prove2.me/theorems/c6a6f28a-734a-4ce4-845b-efe92a5944f7
-- title:
--   P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null is Open dom 3785c1c9bd0c: P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null is Open dom 3785c1c9bd0c
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null is Open dom 3785c1c9bd0c construction uses the P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null is Open dom 3785c1c9bd0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSheetNoRatNull.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSheetNoRatNull.lean#L64-L67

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

theorem P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_isOpen_dom_3785c1c9bd0c {U : Set (Fin d → ℂ)} {s : (Fin d → ℂ) → Fin n → ℂ} (q : MvPolynomial (Fin n) ℂ)
    (hU : IsOpen U) (hsd : DifferentiableOn ℂ s U) : IsOpen (U ∩ s ⁻¹' {x | eval x q ≠ 0}) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartSheetNoRatNull».«isOpen_dom» := P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_isOpen_dom_3785c1c9bd0c
