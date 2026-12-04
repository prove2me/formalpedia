-- Prove2me | Theorems.hex_78.hex_05.Thm_GroundTheory_Automorphic_MultiplicityOne_rconv_eq_zero_of_whittakerOne
-- name    : GroundTheory.Automorphic.MultiplicityOne.rconv_eq_zero_of_whittakerOne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:12.065606+00:00
-- url     : https://prove2.me/theorems/7805c9bd-cf46-5d9d-acb4-c777690c31f0
-- title:
--   Multiplicity One: rconv eq zero of whittaker One
-- statement:
--   The Multiplicity One construction uses the rconv eq zero of whittaker One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/NormOne.lean#L165-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/NormOne.lean#L165-L177

import Mathlib
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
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
open GroundTheory.Automorphic.MultiplicityOne
set_option linter.unusedSectionVars false
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.MultiplicityOne.rconv_eq_zero_of_whittakerOne {φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)} (hφ : φ ∈ cuspidalL2 μ)
    {f : CompactlySupportedContinuousMap (normOneGL K n) ℂ} (hf : IsSmoothTest f)
    (h : ∀ x, whittakerOne (rconv Γ₁ μ f φ) x = 0) (x : normOneGL K n) :
    rconv Γ₁ μ f φ x = 0 := by sorry
