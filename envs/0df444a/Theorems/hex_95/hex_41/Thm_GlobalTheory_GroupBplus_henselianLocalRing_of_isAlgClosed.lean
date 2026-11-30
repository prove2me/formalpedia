-- Prove2me | Theorems.hex_95.hex_41.Thm_GlobalTheory_GroupBplus_henselianLocalRing_of_isAlgClosed
-- name    : GlobalTheory.GroupBplus.henselianLocalRing_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:35:41.06199+00:00
-- url     : https://prove2.me/theorems/9541bb5d-b9b1-48d6-bb08-cfb84ab46b5c
-- title:
--   Group Bplus: henselian Local Ring of is Alg Closed
-- statement:
--   The Group Bplus construction uses the henselian Local Ring of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselianLocalRingOfIsAlgClosed.lean#L9-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselianLocalRingOfIsAlgClosed.lean#L9-L44

import Mathlib
import Definitions.hex_26.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianLocalRingOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.GroupBplus

theorem GlobalTheory.GroupBplus.henselianLocalRing_of_isAlgClosed (S K : Type) [CommRing S] [IsDomain S] [IsLocalRing S] [IsIntegrallyClosed S]
    [Field K] [IsAlgClosed K] [Algebra S K] [IsFractionRing S K] : HenselianLocalRing S := by sorry
