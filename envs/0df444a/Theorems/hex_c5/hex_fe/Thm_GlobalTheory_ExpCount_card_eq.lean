-- Prove2me | Theorems.hex_c5.hex_fe.Thm_GlobalTheory_ExpCount_card_eq
-- name    : GlobalTheory.ExpCount.card_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:08:06.173528+00:00
-- url     : https://prove2.me/theorems/c5fe8eb0-c664-4a3a-9e65-288b1fec4edd
-- title:
--   Exp Count: card eq
-- statement:
--   The Exp Count construction uses the card eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardExponentTuplesModEqOneOfPrimeNotDvd.lean#L91-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardExponentTuplesModEqOneOfPrimeNotDvd.lean#L91-L156

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_34.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardExponentTuplesModEqOneOfPrimeNotDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.ExpCount

theorem GlobalTheory.ExpCount.card_eq (q l' m k : ℕ) (hm : 0 < m) :
    (Finset.univ.filter fun a : Fin (l' + 1) → Fin m => k * ∑ i ∈ Finset.range (l' + 1), q ^ (m * i) ≡
      ∑ j : Fin (l' + 1), k * q ^ (j : ℕ) * (q ^ (l' + 1)) ^ (a j : ℕ) [MOD (q ^ (l' + 1)) ^ m - 1]).card =
    Nat.card {g : ZMod (l' + 1) → ZMod ((l' + 1) * m) //
      (∀ r, ZMod.castHom (dvd_mul_right (l' + 1) m) (ZMod (l' + 1)) (g r) = r) ∧
      ((k * ∑ i ∈ Finset.range (l' + 1), q ^ (m * i) : ℕ) : ZMod (q ^ ((l' + 1) * m) - 1)) =
        ∑ r, (k : ZMod (q ^ ((l' + 1) * m) - 1)) * (q : ZMod (q ^ ((l' + 1) * m) - 1)) ^ (g r).val} := by sorry
