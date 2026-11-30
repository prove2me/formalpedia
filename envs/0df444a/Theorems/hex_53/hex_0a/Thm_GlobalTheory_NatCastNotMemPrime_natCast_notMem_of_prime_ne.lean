-- Prove2me | Theorems.hex_53.hex_0a.Thm_GlobalTheory_NatCastNotMemPrime_natCast_notMem_of_prime_ne
-- name    : GlobalTheory.NatCastNotMemPrime.natCast_notMem_of_prime_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:06:09.715134+00:00
-- url     : https://prove2.me/theorems/530a7e40-b5a1-49da-908a-5f4f7152189d
-- title:
--   Nat Cast Not Mem Prime: nat Cast not Mem of prime ne
-- statement:
--   The Nat Cast Not Mem Prime construction uses the nat Cast not Mem of prime ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NatCastNotMemOfPrimeNe.lean#L5-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NatCastNotMemOfPrimeNe.lean#L5-L14

import Mathlib
import Definitions.hex_d3.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastNotMemOfPrimeNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NatCastNotMemPrime

theorem GlobalTheory.NatCastNotMemPrime.natCast_notMem_of_prime_ne {A : Type} [inst : CommRing A] (P : Ideal A)
    [hP : Ideal.IsPrime P] {p l : ℕ} (hp : Nat.Prime p) (hl : Nat.Prime l) (hne : l ≠ p)
    (hpP : (↑p : A) ∈ P) : (↑l : A) ∉ P := by sorry
