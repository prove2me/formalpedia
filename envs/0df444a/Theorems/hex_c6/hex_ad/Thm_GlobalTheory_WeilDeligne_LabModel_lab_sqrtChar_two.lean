-- Prove2me | Theorems.hex_c6.hex_ad.Thm_GlobalTheory_WeilDeligne_LabModel_lab_sqrtChar_two
-- name    : GlobalTheory.WeilDeligne.LabModel.lab_sqrtChar_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:37.334801+00:00
-- url     : https://prove2.me/theorems/c6adbf90-9fd0-5f28-9097-142dcd59601e
-- title:
--   Lab Model: lab sqrt Char two
-- statement:
--   The Lab Model construction uses the lab sqrt Char two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsLabOfOrder.lean#L98-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsLabOfOrder.lean#L98-L114

import Mathlib
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_38.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsLabOfOrder
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c9.hex_a6.Thm_GlobalTheory_WeilDeligne_isSmooth_sqrtChar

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

theorem GlobalTheory.WeilDeligne.LabModel.lab_sqrtChar_two {h : IsPlaceOver A w} {τ : Fbar 2 →* ℂ} {γ : G E Ω}
    (H : TeichmullerInertiaLabelCondition A w τ γ) {ϖ : 𝓞 E} (h1 : ϖ ∈ w.asIdeal)
    (h2 : ϖ ∉ w.asIdeal ^ 2) {x : Ω} (hx : x ^ 2 = algebraMap E Ω (ϖ : E)) :
    ¬ WD.tame (WD.lpOfChar h _ (isSmooth_sqrtChar h hx)) ∧
      WD.lab τ γ (WD.lpOfChar h _ (isSmooth_sqrtChar h hx)) = 1 := by sorry
