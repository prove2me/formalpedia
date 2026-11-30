-- Prove2me | Theorems.hex_4b.hex_c8.Thm_GlobalTheory_natCard_quotient_pow_eq
-- name    : GlobalTheory.natCard_quotient_pow_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:36:26.677486+00:00
-- url     : https://prove2.me/theorems/4bc87a00-5b89-4f96-bdb0-ec677d7fc8a3
-- title:
--   Global Theory: nat Card quotient pow eq
-- statement:
--   The Global Theory construction uses the nat Card quotient pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionBySetPowFreeOfCardPowNumberField.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionBySetPowFreeOfCardPowNumberField.lean#L53-L56

import Mathlib
import Definitions.hex_e6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionBySetPowFreeOfCardPowNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.natCard_quotient_pow_eq (F : Type) [Field F] [NumberField F] (w0 : Ideal (𝓞 F)) (r : ℕ) :
    Nat.card (𝓞 F ⧸ w0 ^ r) = Nat.card (𝓞 F ⧸ w0) ^ r := by sorry
