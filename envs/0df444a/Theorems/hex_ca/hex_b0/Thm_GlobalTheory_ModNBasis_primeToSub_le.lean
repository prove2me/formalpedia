-- Prove2me | Theorems.hex_ca.hex_b0.Thm_GlobalTheory_ModNBasis_primeToSub_le
-- name    : GlobalTheory.ModNBasis.primeToSub_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:47:02.552585+00:00
-- url     : https://prove2.me/theorems/cab0c74f-5538-4024-8d44-c9f1e0ce8521
-- title:
--   Mod NBasis: prime To Sub le
-- statement:
--   The Mod NBasis construction uses the prime To Sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisModN.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisModN.lean#L14-L18

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisModN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.ModNBasis
variable {O : Type*} [CommRing O] [IsDedekindDomain O]

theorem GlobalTheory.ModNBasis.primeToSub_le {n : O} (hn : ¬ IsUnit n) : primeToSub n ≤ nonZeroDivisors O := by sorry
