-- Prove2me | Theorems.hex_64.hex_b1.Thm_GlobalTheory_KZ_ES_CongruenceDescent_coprime_card_of_pow_eq_one
-- name    : GlobalTheory.KZ.ES.CongruenceDescent.coprime_card_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:34:45.213437+00:00
-- url     : https://prove2.me/theorems/64b19fcc-2237-41b7-b982-073934302b67
-- title:
--   Congruence Descent: coprime card of pow eq one
-- statement:
--   The Congruence Descent construction uses the coprime card of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelMulPowOfInvariantModPow.lean#L64-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelMulPowOfInvariantModPow.lean#L64-L72

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.CongruenceDescent

theorem GlobalTheory.KZ.ES.CongruenceDescent.coprime_card_of_pow_eq_one {Q : Type} [Group Q] [Finite Q] {l m : ℕ} (hl : l.Prime) (hm : l.Coprime m)
    (h : ∀ x : Q, x ^ m = 1) : l.Coprime (Nat.card Q) := by sorry
