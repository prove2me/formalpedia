-- Prove2me | Theorems.hex_d0.hex_31.Thm_GroundTheory_Automorphic_CuspidalSpectrum_detModule_diagUnits_posIdele
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.detModule_diagUnits_posIdele
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:55:45.057793+00:00
-- url     : https://prove2.me/theorems/d031a30d-8fbf-54ca-baa1-f4d1cc8c87fb
-- title:
--   Cuspidal Spectrum: det Module diag Units pos Idele
-- statement:
--   The Cuspidal Spectrum construction uses the det Module diag Units pos Idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsHeight.lean#L106-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsHeight.lean#L106-L111

import Mathlib
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.detModule_diagUnits_posIdele {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) :
    (Reduction.detModule K n (Reduction.diagUnits n fun i =>
      Reduction.posIdele (K := K) (ρ i) (hρ i)) : ℝ) = (∏ i, ρ i) ^ Module.finrank ℚ K := by sorry
