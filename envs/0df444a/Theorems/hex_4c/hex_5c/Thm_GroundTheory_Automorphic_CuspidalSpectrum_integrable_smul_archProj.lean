-- Prove2me | Theorems.hex_4c.hex_5c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_integrable_smul_archProj
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.integrable_smul_archProj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:24:45.92933+00:00
-- url     : https://prove2.me/theorems/4c5cb3f2-6029-5b84-8419-c391ef03a3d3
-- title:
--   Cuspidal Spectrum: integrable smul arch Proj
-- statement:
--   The Cuspidal Spectrum construction uses the integrable smul arch Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsArchConv.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsArchConv.lean#L37-L43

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
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (σ : UnitaryRep (normOneGL K n) H)
  (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
  (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure]
  {β : ArchMatrix K n → ℝ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.integrable_smul_archProj (hβ : Continuous β) (hβc : HasCompactSupport β)
    (hβu : tsupport β ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n)) (u : H) :
    Integrable (fun A : ArchUnits K n => (β A : ℂ) • σ (archProj K n A) u) ν := by sorry
