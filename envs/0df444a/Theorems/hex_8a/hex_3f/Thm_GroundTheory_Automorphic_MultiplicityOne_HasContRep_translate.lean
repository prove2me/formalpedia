-- Prove2me | Theorems.hex_8a.hex_3f.Thm_GroundTheory_Automorphic_MultiplicityOne_HasContRep_translate
-- name    : GroundTheory.Automorphic.MultiplicityOne.HasContRep.translate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:28:55.59929+00:00
-- url     : https://prove2.me/theorems/8a3fceb5-c13e-5574-8322-0a549b52bcfb
-- title:
--   Has Cont Rep: translate
-- statement:
--   The Has Cont Rep construction uses the translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Functional.lean#L126-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Functional.lean#L126-L137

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

theorem GroundTheory.Automorphic.MultiplicityOne.HasContRep.translate {φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)} {F : normOneGL K n → ℂ}
    (h : HasContRep μ φ F) (x : normOneGL K n) :
    HasContRep μ (rightRegularRep Γ₁ μ x φ) (fun y => F (y * x)) := by sorry
