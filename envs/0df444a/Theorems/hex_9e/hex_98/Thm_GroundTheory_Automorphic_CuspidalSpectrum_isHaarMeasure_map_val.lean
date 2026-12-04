-- Prove2me | Theorems.hex_9e.hex_98.Thm_GroundTheory_Automorphic_CuspidalSpectrum_isHaarMeasure_map_val
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.isHaarMeasure_map_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:25:09.271732+00:00
-- url     : https://prove2.me/theorems/9e98e06d-ded5-5b05-a684-519908ff2e55
-- title:
--   Cuspidal Spectrum: is Haar Measure map val
-- statement:
--   The Cuspidal Spectrum construction uses the is Haar Measure map val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsArchConv.lean#L117-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsArchConv.lean#L117-L119

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_f1.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsArchConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped InnerProductSpace ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.isHaarMeasure_map_val (ν' : Measure (archGroup K n)) [ν'.IsHaarMeasure] :
    (ν'.map (fun a : archGroup K n => (a : ArchUnits K n))).IsHaarMeasure := by sorry
