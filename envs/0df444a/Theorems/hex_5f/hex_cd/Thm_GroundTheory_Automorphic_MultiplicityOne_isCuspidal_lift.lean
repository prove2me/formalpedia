-- Prove2me | Theorems.hex_5f.hex_cd.Thm_GroundTheory_Automorphic_MultiplicityOne_isCuspidal_lift
-- name    : GroundTheory.Automorphic.MultiplicityOne.isCuspidal_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:09.527248+00:00
-- url     : https://prove2.me/theorems/5fcd5521-b7e9-57ac-959f-94b8bfdc6627
-- title:
--   Multiplicity One: is Cuspidal lift
-- statement:
--   The Multiplicity One construction uses the is Cuspidal lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/NormOne.lean#L80-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/NormOne.lean#L80-L90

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

theorem GroundTheory.Automorphic.MultiplicityOne.isCuspidal_lift {ϕ : normOneGL K n → ℂ}
    (hϕ : ∀ r : ℕ, 0 < r → r < n → ∀ x : normOneGL K n,
      ∫ X in unipFundamentalDomain K n r, ϕ (unipOne K n r X * x) ∂unipMeasure K n r = 0) :
    IsCuspidal (lift ϕ) := by sorry
