-- Prove2me | Theorems.hex_b0.hex_67.Thm_Kisage_protocol_delete_requires_active_intent
-- name    : Kisage.protocol_delete_requires_active_intent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:20:00.03149+00:00
-- url     : https://prove2.me/theorems/b0675342-2102-552f-86f5-6a1e1eacbd1a
-- title:
--   Kisage: protocol delete requires active intent
-- statement:
--   The saved active delete Intent is allowed to execute; an unrelated or unresolved
--       Pending cannot be used as a fresh delete. Settled eligibility is checked at Intent.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L505-L512
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L505-L512

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol
set_option autoImplicit true
open Kisage

theorem Kisage.protocol_delete_requires_active_intent
    {s s' : ProtocolState} {path : PathID} {actor : ActorID} {value : Value}
    (h : Step s (.providerApply (.delete path actor value)) s') :
    s.active = some (.delete path actor value) ∧
    s.storeEntry = some (EnvExecution.delete path actor value).intentEntry ∧
    s.visibleEnv = .presentLeaf value ∧ s'.visibleEnv = .absent ∧ s.gate.blocked = false := by sorry
