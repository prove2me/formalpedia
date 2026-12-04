-- Prove2me | Theorems.hex_4e.hex_79.Thm_GlobalTheory_WeilDeligne_LabModel_lab_mul_wild
-- name    : GlobalTheory.WeilDeligne.LabModel.lab_mul_wild
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:20:14.806201+00:00
-- url     : https://prove2.me/theorems/4e796b7c-3d2e-555c-9eb9-c39da73db779
-- title:
--   Lab Model: lab mul wild
-- statement:
--   The Lab Model construction uses the lab mul wild property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsLabOfOrder.lean#L23-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsLabOfOrder.lean#L23-L37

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

theorem GlobalTheory.WeilDeligne.LabModel.lab_mul_wild {h : IsPlaceOver A w} {τ : Fbar g →* ℂ} {γ u : G E Ω}
    (H : TeichmullerInertiaLabelCondition A w τ γ) (hu : u ∈ Wild E A) (x : WD h) :
    WD.lab τ (γ * u) x = WD.lab τ γ x := by sorry
