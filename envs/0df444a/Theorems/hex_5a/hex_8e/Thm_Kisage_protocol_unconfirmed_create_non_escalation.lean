-- Prove2me | Theorems.hex_5a.hex_8e.Thm_Kisage_protocol_unconfirmed_create_non_escalation
-- name    : Kisage.protocol_unconfirmed_create_non_escalation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:17:21.936306+00:00
-- url     : https://prove2.me/theorems/5a8effe0-5a24-4c42-a961-1ec3802a8053
-- title:
--   Kisage: protocol unconfirmed create non escalation
-- statement:
--   The Kisage construction uses the protocol unconfirmed create non escalation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L481-L493
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L481-L493

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol
set_option autoImplicit true
open Kisage

theorem Kisage.protocol_unconfirmed_create_non_escalation
    {s s' : ProtocolState} {actor : ActorID} {granted : PermSet}
    (h : Step s (.recover actor granted) s') (e e' : OwnerEntry) (p : PendingIntent)
    (hOwner : s.storeEntry = some e) (hPend : e.pending = some p)
    (hPrev : p.previousEntry = none) (hAfter : s'.storeEntry = some e') :
    e'.origin = .modified := by sorry
