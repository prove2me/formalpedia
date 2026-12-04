-- Prove2me | Theorems.hex_b6.hex_91.Thm_GroundTheory_Automorphic_MultiplicityOne_whittakerOne_uOne_mul
-- name    : GroundTheory.Automorphic.MultiplicityOne.whittakerOne_uOne_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:11.442269+00:00
-- url     : https://prove2.me/theorems/b691a44b-f24a-5778-8f2f-9311aad9ef59
-- title:
--   Multiplicity One: whittaker One u One mul
-- statement:
--   The Multiplicity One construction uses the whittaker One u One mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Functional.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Functional.lean#L24-L29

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

theorem GroundTheory.Automorphic.MultiplicityOne.whittakerOne_uOne_mul {ϕ : normOneGL K n → ℂ} (hc : Continuous ϕ)
    (hl : ∀ γ ∈ Γ₁, ∀ y, ϕ (γ * y) = ϕ y) (X : Pos n → 𝔸[K]) (x : normOneGL K n) :
    whittakerOne ϕ (uOne X * x) =
      (GroundTheory.Global.adelicChar K (supSum 0 X) : ℂ) * whittakerOne ϕ x := by sorry
