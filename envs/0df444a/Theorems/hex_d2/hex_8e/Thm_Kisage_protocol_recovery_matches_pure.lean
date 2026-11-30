-- Prove2me | Theorems.hex_d2.hex_8e.Thm_Kisage_protocol_recovery_matches_pure
-- name    : Kisage.protocol_recovery_matches_pure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:20:47.699655+00:00
-- url     : https://prove2.me/theorems/d28e9182-b4c8-4d1a-9b7f-af4a79be851d
-- title:
--   Kisage: protocol recovery matches pure
-- statement:
--   Recovery uses exactly the pure model, including canceled creates, update rollback,
--       delete confirmation/rollback and refusal of Unknown/third values or insufficient Own.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L472-L479
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L472-L479

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol
set_option autoImplicit true
open Kisage

theorem Kisage.protocol_recovery_matches_pure {s s' : ProtocolState} {actor : ActorID} {granted : PermSet}
    (h : Step s (.recover actor granted) s') :
    (pureRecoverPath actor s.storeEntry s.visibleEnv s.ancestor granted).authorized = true ∧
      s'.storeEntry = (pureRecoverPath actor s.storeEntry s.visibleEnv s.ancestor granted).virtualOwner := by sorry
