-- Prove2me | Theorems.hex_a9.hex_1f.Thm_GroundTheory_Automorphic_MultiplicityOne_hasContRep_rconv
-- name    : GroundTheory.Automorphic.MultiplicityOne.hasContRep_rconv
-- status  : Open
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:07.3799+00:00
-- url     : https://prove2.me/theorems/a91fcbdf-953f-5fe7-9301-ad134be1da0c
-- title:
--   Multiplicity One: has Cont Rep rconv
-- statement:
--   The Multiplicity One construction uses the has Cont Rep rconv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Functional.lean#L115-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Functional.lean#L115-L124

import Mathlib
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
import Definitions.hex_b4.hex_91.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Functional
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
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable {μ}
variable (μ)

theorem GroundTheory.Automorphic.MultiplicityOne.hasContRep_rconv (f : CompactlySupportedContinuousMap (normOneGL K n) ℂ)
    (φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)) :
    HasContRep μ ((rightRegularRep Γ₁ μ).integrated μ (UnitaryRep.ccToL1 μ f) φ)
      (rconv Γ₁ μ f φ) := by sorry
