-- Prove2me | Theorems.hex_5c.hex_d0.Thm_GroundTheory_Automorphic_MultiplicityOne_norm_whittakerOne_le
-- name    : GroundTheory.Automorphic.MultiplicityOne.norm_whittakerOne_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:10.482897+00:00
-- url     : https://prove2.me/theorems/5cd0e82d-66f4-500d-b57c-e7289a5a46d5
-- title:
--   Multiplicity One: norm whittaker One le
-- statement:
--   The Multiplicity One construction uses the norm whittaker One le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Functional.lean#L70-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Functional.lean#L70-L78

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

theorem GroundTheory.Automorphic.MultiplicityOne.norm_whittakerOne_le {ϕ : normOneGL K n → ℂ} {B : ℝ} (hB : ∀ y, ‖ϕ y‖ ≤ B)
    (x : normOneGL K n) : ‖whittakerOne ϕ x‖ ≤ B := by sorry
