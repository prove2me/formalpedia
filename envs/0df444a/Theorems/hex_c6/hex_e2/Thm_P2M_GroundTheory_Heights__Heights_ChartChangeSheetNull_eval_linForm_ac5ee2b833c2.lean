-- Prove2me | Theorems.hex_c6.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_eval_linForm_ac5ee2b833c2
-- name    : P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_eval_linForm_ac5ee2b833c2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:16:00.860153+00:00
-- url     : https://prove2.me/theorems/c6e29749-82e5-532b-86b1-f47be39c5532
-- title:
--   P2 M Ground Theory Heights  Heights Chart Change Sheet Null eval lin Form ac5ee2b833c2: P2 M Ground Theory Heights  Heights Chart Change Sheet Null eval lin Form ac5ee2b833c2
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Change Sheet Null eval lin Form ac5ee2b833c2 construction uses the P2 M Ground Theory Heights  Heights Chart Change Sheet Null eval lin Form ac5ee2b833c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PChartChangeSheetNull.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PChartChangeSheetNull.lean#L18-L19

import Mathlib
import Definitions.hex_4d.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartChangeSheetNull
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_dc.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartChangeSheetNull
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
open GroundTheory.Heights₂.Heights.ChartChangeSheetNull
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_eval_linForm_ac5ee2b833c2 (u x : Fin n → ℂ) : eval x (linForm u) = linEval u x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartChangeSheetNull».«eval_linForm» := P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_eval_linForm_ac5ee2b833c2
