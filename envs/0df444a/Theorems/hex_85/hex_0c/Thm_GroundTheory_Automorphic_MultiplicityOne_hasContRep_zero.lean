-- Prove2me | Theorems.hex_85.hex_0c.Thm_GroundTheory_Automorphic_MultiplicityOne_hasContRep_zero
-- name    : GroundTheory.Automorphic.MultiplicityOne.hasContRep_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:14.136773+00:00
-- url     : https://prove2.me/theorems/850c4bc7-457d-5c0f-b7d2-e9e73ac018f3
-- title:
--   Multiplicity One: has Cont Rep zero
-- statement:
--   The Multiplicity One construction uses the has Cont Rep zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Functional.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Functional.lean#L91-L95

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

theorem GroundTheory.Automorphic.MultiplicityOne.hasContRep_zero : HasContRep μ (0 : Lp ℂ 2 (quotientMeasure Γ₁ μ)) 0 := by sorry
