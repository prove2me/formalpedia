-- Prove2me | Theorems.hex_59.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_differentiable_eval_a99561e500fa
-- name    : P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_differentiable_eval_a99561e500fa
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:01.62948+00:00
-- url     : https://prove2.me/theorems/59c0084f-e53b-5035-b363-63a01f4752dd
-- title:
--   P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null differentiable eval a99561e500fa: P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null differentiable eval a99561e500fa
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null differentiable eval a99561e500fa construction uses the P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null differentiable eval a99561e500fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSheetNoRatNull.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSheetNoRatNull.lean#L20-L25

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

theorem P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_differentiable_eval_a99561e500fa (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ => eval z P) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartSheetNoRatNull».«differentiable_eval» := P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_differentiable_eval_a99561e500fa
