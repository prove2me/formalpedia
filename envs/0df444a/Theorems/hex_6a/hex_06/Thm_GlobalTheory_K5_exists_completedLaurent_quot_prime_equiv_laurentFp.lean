-- Prove2me | Theorems.hex_6a.hex_06.Thm_GlobalTheory_K5_exists_completedLaurent_quot_prime_equiv_laurentFp
-- name    : GlobalTheory.K5.exists_completedLaurent_quot_prime_equiv_laurentFp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:00:50.776312+00:00
-- url     : https://prove2.me/theorems/6a064fca-5fe0-4a06-ba5b-412c70bb591e
-- title:
--   K5: exists completed Laurent quot prime equiv laurent Fp
-- statement:
--   The K5 construction uses the exists completed Laurent quot prime equiv laurent Fp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCompletedLaurentQuotPrimeEquivLaurentFp.lean#L51-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCompletedLaurentQuotPrimeEquivLaurentFp.lean#L51-L76

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_08.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletedLaurentQuotPrimeEquivLaurentFp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5

theorem GlobalTheory.K5.exists_completedLaurent_quot_prime_equiv_laurentFp (p : ℕ) [Fact p.Prime] : ∃ e : (O0 p ⧸ Ideal.span {(p : O0 p)}) ≃+* LaurentSeries (ZMod p),
    e (Ideal.Quotient.mk _ (qO p)) = HahnSeries.single (1 : ℤ) (1 : ZMod p) := by sorry
