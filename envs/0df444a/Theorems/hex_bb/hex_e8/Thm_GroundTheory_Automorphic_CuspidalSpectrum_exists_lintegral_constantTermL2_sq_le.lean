-- Prove2me | Theorems.hex_bb.hex_e8.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_lintegral_constantTermL2_sq_le
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.exists_lintegral_constantTermL2_sq_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:05:36.997313+00:00
-- url     : https://prove2.me/theorems/bbe865b0-41b0-5dd2-aa31-84b082b3ac26
-- title:
--   Cuspidal Spectrum: exists lintegral constant Term L2 sq le
-- statement:
--   The Cuspidal Spectrum construction uses the exists lintegral constant Term L2 sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsLintegralConstantTermL2SqLe.lean#L230-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsLintegralConstantTermL2SqLe.lean#L230-L236

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
local notation "Γ₁" => rationalGLOne K n

theorem GroundTheory.Automorphic.CuspidalSpectrum.exists_lintegral_constantTermL2_sq_le (r : ℕ) {S : Set (normOneGL K n)} (hS : IsCompact S) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : Lp ℂ 2 (quotientMeasure Γ₁ μ),
      (∫⁻ y in S, ‖constantTermL2 μ r φ y‖ₑ ∂μ) ^ 2 ≤ C * ‖φ‖ₑ ^ 2 := by sorry
