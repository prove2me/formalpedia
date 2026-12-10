-- Prove2me | Theorems.hex_6e.hex_44.Thm_GlobalTheory_Poinc_Cover_coeff_int
-- name    : GlobalTheory.Poinc.Cover.coeff_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T12:43:27.456185+00:00
-- url     : https://prove2.me/theorems/6e44ae40-5902-521b-8c66-022be7186aea
-- title:
--   Cover: coeff int
-- statement:
--   The Cover construction uses the coeff int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothConeInteriorDefiniteBalancedForm.lean#L86-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothConeInteriorDefiniteBalancedForm.lean#L86-L112

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_28.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothConeInteriorDefiniteBalancedForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Cover

theorem GlobalTheory.Poinc.Cover.coeff_int {O : Type} [CommRing O] {bar : O → O} {X : Type} [AddCommGroup X] [Module O X] {m : ℕ}
    {γ : Fin m → LinearMap.BilinForm ℤ X} (hmem : ∀ i, γ i ∈ balForms bar X)
    (hb : IsPartOfBasis fun i => (⟨γ i, hmem i⟩ : balForms bar X)) {β : LinearMap.BilinForm ℤ X}
    (hβ : β ∈ balForms bar X) {c : Fin m → ℝ} (hs : toReal β = ∑ i, c i • toReal (γ i)) :
    ∃ n : Fin m → ℤ, ∀ i, c i = n i := by sorry
