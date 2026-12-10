-- Prove2me | Theorems.hex_5b.hex_18.Thm_GlobalTheory_ConeInterior_exists_pos_comb
-- name    : GlobalTheory.ConeInterior.exists_pos_comb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:06:04.858296+00:00
-- url     : https://prove2.me/theorems/5b1871b0-38b8-5098-848d-fd7d54077114
-- title:
--   Cone Interior: exists pos comb
-- statement:
--   The Cone Interior construction uses the exists pos comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosCombinationSmoothConeSymmIntForm.lean#L37-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosCombinationSmoothConeSymmIntForm.lean#L37-L52

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_83.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosCombinationSmoothConeSymmIntForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open GlobalTheory GlobalTheory.ConeInterior
variable {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
  [Module.Finite O X]

theorem GlobalTheory.ConeInterior.exists_pos_comb (hP : IsPolFanOn bar φ X) {β : LinearMap.BilinForm ℤ X} (hβ : β ∈ balForms bar X)
    (hp : toReal β ∈ psdCone bar X) :
    ∃ (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (cf : Fin m → ℕ),
      IsCone bar φ γ ∧ (∀ j, 0 < cf j) ∧ β = ∑ j, cf j • γ j := by sorry
