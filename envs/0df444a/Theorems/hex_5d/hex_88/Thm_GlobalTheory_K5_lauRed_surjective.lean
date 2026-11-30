-- Prove2me | Theorems.hex_5d.hex_88.Thm_GlobalTheory_K5_lauRed_surjective
-- name    : GlobalTheory.K5.lauRed_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:44:59.072933+00:00
-- url     : https://prove2.me/theorems/5d88a4af-3815-4e54-958f-d7007795591c
-- title:
--   K5: lau Red surjective
-- statement:
--   The K5 construction uses the lau Red surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCompletedLaurentQuotPrimeEquivLaurentFp.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCompletedLaurentQuotPrimeEquivLaurentFp.lean#L17-L23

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

theorem GlobalTheory.K5.lauRed_surjective (p : ℕ) [Fact p.Prime] : Function.Surjective (lauRed p) := by sorry
