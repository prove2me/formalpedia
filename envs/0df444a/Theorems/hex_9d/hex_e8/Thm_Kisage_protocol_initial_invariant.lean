-- Prove2me | Theorems.hex_9d.hex_e8.Thm_Kisage_protocol_initial_invariant
-- name    : Kisage.protocol_initial_invariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:20:31.10918+00:00
-- url     : https://prove2.me/theorems/9de8eb65-1624-4643-9695-0837ea38ff97
-- title:
--   Kisage: protocol initial invariant
-- statement:
--   The Kisage construction uses the protocol initial invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L377-L381
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L377-L381

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol
set_option autoImplicit true
open Kisage

theorem Kisage.protocol_initial_invariant (obs : Observed) (owner : Option OwnerEntry)
    (reservation : Option ActorID) (foreignPending : Option OwnerEntry) (history : Option ActorID)
    (hHistory : EntryProvenance history owner) (hExclusive : reservation ≠ none → owner = none) :
    ProtocolInvariant (initialProtocolState obs owner reservation foreignPending history) := by sorry
