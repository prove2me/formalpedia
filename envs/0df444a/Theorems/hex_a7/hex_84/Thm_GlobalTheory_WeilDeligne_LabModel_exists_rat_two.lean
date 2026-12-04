-- Prove2me | Theorems.hex_a7.hex_84.Thm_GlobalTheory_WeilDeligne_LabModel_exists_rat_two
-- name    : GlobalTheory.WeilDeligne.LabModel.exists_rat_two
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:19:43.143696+00:00
-- url     : https://prove2.me/theorems/a7847144-429f-56a4-98ac-a36cd067d0e0
-- title:
--   Lab Model: exists rat two
-- statement:
--   The Lab Model construction uses the exists rat two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsLabOfOrder.lean#L389-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsLabOfOrder.lean#L389-L406

import Mathlib
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_38.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsLabOfOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.CyclotomicNorms Polynomial Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.LabModel
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.WeilDeligne.LabModel.exists_rat_two (K : Type) [Field K] [Algebra ℚ K] [IsAlgClosure ℚ K] :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (B : ValuationSubring K) (hB : IsPlaceOver B v)
      (τ : Fbar 2 →* ℂ) (γ : G ℚ K) (L : WD hB), TameGenAt B γ ∧ TeichmullerInertiaLabelCondition B v τ γ ∧
      L.lpDim = 1 ∧ ¬ L.tame ∧ WD.lab τ γ L = 1 := by sorry
