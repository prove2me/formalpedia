-- Prove2me | Theorems.hex_79.hex_65.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archGroupEquiv_apply
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.archGroupEquiv_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:24:53.218978+00:00
-- url     : https://prove2.me/theorems/796543ba-99d3-55d2-b8b2-8d60631d8c1d
-- title:
--   Cuspidal Spectrum: arch Group Equiv apply
-- statement:
--   The Cuspidal Spectrum construction uses the arch Group Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsArchConv.lean#L114-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsArchConv.lean#L114-L115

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.archGroupEquiv_apply (a : archGroup K n) :
    archGroupEquiv K n a = (a : ArchUnits K n) := by sorry

attribute [defeq] GroundTheory.Automorphic.CuspidalSpectrum.archGroupEquiv_apply
