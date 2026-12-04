-- Prove2me | Theorems.hex_cb.hex_5a.Thm_GroundTheory_Automorphic_MultiplicityOne_whittakerOne_mul_right
-- name    : GroundTheory.Automorphic.MultiplicityOne.whittakerOne_mul_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:37:27.753162+00:00
-- url     : https://prove2.me/theorems/cb5a2fcb-39ee-53c7-80b1-c3d136168c3b
-- title:
--   Multiplicity One: whittaker One mul right
-- statement:
--   The Multiplicity One construction uses the whittaker One mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Functional.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Functional.lean#L31-L34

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

theorem GroundTheory.Automorphic.MultiplicityOne.whittakerOne_mul_right (ϕ : normOneGL K n → ℂ) (x y : normOneGL K n) :
    whittakerOne (fun z => ϕ (z * y)) x = whittakerOne ϕ (x * y) := by sorry
