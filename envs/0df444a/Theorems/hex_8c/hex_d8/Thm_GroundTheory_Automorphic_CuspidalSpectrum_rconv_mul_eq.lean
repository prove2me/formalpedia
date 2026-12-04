-- Prove2me | Theorems.hex_8c.hex_d8.Thm_GroundTheory_Automorphic_CuspidalSpectrum_rconv_mul_eq
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.rconv_mul_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:54:09.230875+00:00
-- url     : https://prove2.me/theorems/8cd8da11-4f24-53f9-ac5c-c3ef7fa0af72
-- title:
--   Cuspidal Spectrum: rconv mul eq
-- statement:
--   The Cuspidal Spectrum construction uses the rconv mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/RconvDiff.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/RconvDiff.lean#L30-L36

import Mathlib
import Definitions.hex_0b.hex_8d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DiffBound
import Definitions.hex_f1.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusReduction
import Definitions.hex_ba.hex_e5.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_RconvDiff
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
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.CuspidalSpectrum.rconv_mul_eq (f : CompactlySupportedContinuousMap (normOneGL K n) ℂ)
    (φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)) (x g : normOneGL K n) :
    rconv Γ₁ μ f φ (x * g) = rconv Γ₁ μ (ccTranslate g f) φ x := by sorry
