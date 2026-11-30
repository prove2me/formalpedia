-- Prove2me | Theorems.hex_d6.hex_b4.Thm_GlobalTheory_DualParts_card_le_of_injective_chars
-- name    : GlobalTheory.DualParts.card_le_of_injective_chars
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:16:52.527928+00:00
-- url     : https://prove2.me/theorems/d6b4043c-0552-4c35-873b-053cb128f82c
-- title:
--   Dual Parts: card le of injective chars
-- statement:
--   The Dual Parts construction uses the card le of injective chars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjDualPartsKilledOfPerfectPairing.lean#L5-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjDualPartsKilledOfPerfectPairing.lean#L5-L24

import Mathlib
import Definitions.hex_33.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjDualPartsKilledOfPerfectPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DualParts

theorem GlobalTheory.DualParts.card_le_of_injective_chars (G H : Type) [CommGroup G] [Finite G] (U : Type) [CommRing U]
    [IsDomain U] (f : H → (G →* Uˣ)) (hf : Function.Injective f) :
    Finite H ∧ Nat.card H ≤ Nat.card G := by sorry
