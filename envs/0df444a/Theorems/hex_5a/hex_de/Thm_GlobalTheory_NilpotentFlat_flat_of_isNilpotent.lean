-- Prove2me | Theorems.hex_5a.hex_de.Thm_GlobalTheory_NilpotentFlat_flat_of_isNilpotent
-- name    : GlobalTheory.NilpotentFlat.flat_of_isNilpotent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:30:45.500796+00:00
-- url     : https://prove2.me/theorems/5adeee21-3b0c-5e0f-9376-c6ec2a75bef8
-- title:
--   Nilpotent Flat: flat of is Nilpotent
-- statement:
--   The Nilpotent Flat construction uses the flat of is Nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RTensorInjectiveOfPowSmulEqBot.lean#L138-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RTensorInjectiveOfPowSmulEqBot.lean#L138-L168

import Mathlib
import Definitions.hex_29.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RTensorInjectiveOfPowSmulEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct LinearMap Function
open GlobalTheory GlobalTheory.NilpotentFlat
variable {B : Type} [CommRing B]

theorem GlobalTheory.NilpotentFlat.flat_of_isNilpotent : ∀ (B : Type) [CommRing B] (I : Ideal B), IsNilpotent I →
    ∀ (M : Type) [AddCommGroup M] [Module B M],
      Module.Flat (B ⧸ I) (M ⧸ (I • ⊤ : Submodule B M)) →
      Function.Injective (TensorProduct.lift ((LinearMap.lsmul B M).comp I.subtype)) →
      Module.Flat B M := by sorry
