-- Prove2me | Theorems.hex_77.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_affChart_sheet_eventuallyEq_a21e93f23a8c
-- name    : P2M_GroundTheory_Heights__Heights_affChart_sheet_eventuallyEq_a21e93f23a8c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:16.126535+00:00
-- url     : https://prove2.me/theorems/77d2d4c5-8a39-5169-b7b9-9aad2964be30
-- title:
--   P2 M Ground Theory Heights  Heights aff Chart sheet eventually Eq a21e93f23a8c: P2 M Ground Theory Heights  Heights aff Chart sheet eventually Eq a21e93f23a8c
-- statement:
--   The P2 M Ground Theory Heights  Heights aff Chart sheet eventually Eq a21e93f23a8c construction uses the P2 M Ground Theory Heights  Heights aff Chart sheet eventually Eq a21e93f23a8c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L103-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L103-L112

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPlaneSliceMass
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyChartDensity
import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPlaneSliceMass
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
open MvPolynomial MeasureTheory Filter Topology ComplexSets
open scoped ContDiff Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_affChart_sheet_eventuallyEq_a21e93f23a8c {e : ℕ} {y : Fin e → ℂ} {s : (Fin e → ℂ) → Fin (e + 1) → ℂ}
    (h : IsSheetAt (affChartIdeal e) (tailProj e) (Fin.cons 1 y) s) :
    s =ᶠ[𝓝 y] fun y' => (Fin.cons 1 y' : Fin (e + 1) → ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«affChart_sheet_eventuallyEq» := P2M_GroundTheory_Heights__Heights_affChart_sheet_eventuallyEq_a21e93f23a8c
