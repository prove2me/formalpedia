-- Prove2me | Theorems.hex_da.hex_ed.Thm_GlobalTheory_exists_length_eq_and_card_eq_pow
-- name    : GlobalTheory.exists_length_eq_and_card_eq_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:57:13.899546+00:00
-- url     : https://prove2.me/theorems/daed0d9b-5f51-4681-9f34-1b00d178f0a7
-- title:
--   Global Theory: exists length eq and card eq pow
-- statement:
--   The Global Theory construction uses the exists length eq and card eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLengthEqAndCardEqPowOfIsFiniteLength.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLengthEqAndCardEqPowOfIsFiniteLength.lean#L32-L36

import Mathlib
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLengthEqAndCardEqPowOfIsFiniteLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_length_eq_and_card_eq_pow (O : Type) [CommRing O] [IsLocalRing O]
    (M : Type) [AddCommGroup M] [Module O M] [Finite M] :
    ∃ n : ℕ, Module.length O M = n ∧ Nat.card M = Nat.card (IsLocalRing.ResidueField O) ^ n := by sorry
