-- Prove2me | Theorems.hex_d6.hex_fe.Thm_GroundTheory_Automorphic_MultiplicityOne_whittakerOne_add
-- name    : GroundTheory.Automorphic.MultiplicityOne.whittakerOne_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:11.13697+00:00
-- url     : https://prove2.me/theorems/d6fe6465-b4ce-5daf-a268-d80290a4bede
-- title:
--   Multiplicity One: whittaker One add
-- statement:
--   The Multiplicity One construction uses the whittaker One add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Functional.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Functional.lean#L51-L57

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

theorem GroundTheory.Automorphic.MultiplicityOne.whittakerOne_add {ϕ ϕ' : normOneGL K n → ℂ} (hc : Continuous ϕ) (hc' : Continuous ϕ')
    (x : normOneGL K n) : whittakerOne (ϕ + ϕ') x = whittakerOne ϕ x + whittakerOne ϕ' x := by sorry
