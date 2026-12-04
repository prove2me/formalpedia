-- Prove2me | Theorems.hex_7f.hex_6a.Thm_GroundTheory_Automorphic_CuspidalSpectrum_matExt_val
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.matExt_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:24:34.808488+00:00
-- url     : https://prove2.me/theorems/7f6a2854-bf35-58c4-af5f-72d749008f5f
-- title:
--   Cuspidal Spectrum: mat Ext val
-- statement:
--   The Cuspidal Spectrum construction uses the mat Ext val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsArchConv.lean#L134-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsArchConv.lean#L134-L139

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.matExt_val (κ : archGroup K n → ℂ) (a : archGroup K n) :
    matExt K n κ ((a : ArchUnits K n) : ArchMatrix K n) = κ a := by sorry
