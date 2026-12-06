-- Prove2me | Theorems.hex_cf.hex_dc.Thm_GroundTheory_Automorphic_MultiplicityOne_eq_zero_of_forall_whittakerOne_rconv_eq_zero
-- name    : GroundTheory.Automorphic.MultiplicityOne.eq_zero_of_forall_whittakerOne_rconv_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:13.068867+00:00
-- url     : https://prove2.me/theorems/cfdce06e-1507-574d-8eda-d48ea36ff5fe
-- title:
--   Multiplicity One: eq zero of forall whittaker One rconv eq zero
-- statement:
--   The Multiplicity One construction uses the eq zero of forall whittaker One rconv eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/NormOne.lean#L225-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/NormOne.lean#L225-L232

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

theorem GroundTheory.Automorphic.MultiplicityOne.eq_zero_of_forall_whittakerOne_rconv_eq_zero {φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)}
    (hφ : φ ∈ cuspidalL2 μ)
    (h : ∀ f, IsSmoothTest f → ∀ x, whittakerOne (rconv Γ₁ μ f φ) x = 0) : φ = 0 := by sorry
