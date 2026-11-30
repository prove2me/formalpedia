-- Prove2me | Theorems.hex_9a.hex_42.Thm_GlobalTheory_ExpCount_eq_zero_of_modEq
-- name    : GlobalTheory.ExpCount.eq_zero_of_modEq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:08:09.620839+00:00
-- url     : https://prove2.me/theorems/9a426c83-f3e6-5e13-9597-6ee946b019e1
-- title:
--   Exp Count: eq zero of mod Eq
-- statement:
--   The Exp Count construction uses the eq zero of mod Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardExponentTuplesModEqOneOfPrimeNotDvd.lean#L9-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardExponentTuplesModEqOneOfPrimeNotDvd.lean#L9-L45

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

theorem GlobalTheory.ExpCount.eq_zero_of_modEq (q l m k c : ℕ) (hq : 2 ≤ q) (hl : l.Prime) (hm : 0 < m) (hlm : ¬ l ∣ m)
    (hreg : Reg q m k) (hc : c < l * m) (hlc : l ∣ c)
    (h : k * (∑ i ∈ Finset.range l, q ^ (m * i)) * q ^ c ≡ k * ∑ i ∈ Finset.range l, q ^ (m * i)
      [MOD q ^ (l * m) - 1]) : c = 0 := by sorry
