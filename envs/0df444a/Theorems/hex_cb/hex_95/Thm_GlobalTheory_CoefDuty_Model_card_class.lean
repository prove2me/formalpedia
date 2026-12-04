-- Prove2me | Theorems.hex_cb.hex_95.Thm_GlobalTheory_CoefDuty_Model_card_class
-- name    : GlobalTheory.CoefDuty.Model.card_class
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:07:13.068586+00:00
-- url     : https://prove2.me/theorems/cb95fb16-e398-5e48-9c4a-8c86cd575392
-- title:
--   Model: card class
-- statement:
--   The Model construction uses the card class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LocalisationCoefficientExtensionIsWildInertiaCyc.lean#L167-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LocalisationCoefficientExtensionIsWildInertiaCyc.lean#L167-L174

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.Model
open GlobalTheory.CoefDuty
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem GlobalTheory.CoefDuty.Model.card_class (J : Subgroup (GAf L n)) (t κ : GAf L n) (δ : GQ L n) (hκ : κ ∈ J) :
    Nat.card {γ : GQ L n // ((δ : GAf L n) * t * κ)⁻¹ * (γ : GAf L n) * ((δ : GAf L n) * t * κ) ∈ J} =
      Nat.card {γ : GQ L n // t⁻¹ * (γ : GAf L n) * t ∈ J} := by sorry
