-- Prove2me | Theorems.hex_4e.hex_0d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_contDiff_matExt
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.contDiff_matExt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:24:40.245779+00:00
-- url     : https://prove2.me/theorems/4e0d9d1d-ddee-5071-b781-fa4e7e814c2a
-- title:
--   Cuspidal Spectrum: cont Diff mat Ext
-- statement:
--   The Cuspidal Spectrum construction uses the cont Diff mat Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsArchConv.lean#L150-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsArchConv.lean#L150-L201

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_f1.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsArchConv
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.contDiff_matExt {κ : archGroup K n → ℂ} (hκ : (isExpLieAlgebra K n).IsTestFunction κ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (matExt K n κ) := by sorry
