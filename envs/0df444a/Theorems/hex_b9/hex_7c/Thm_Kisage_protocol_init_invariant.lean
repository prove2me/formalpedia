-- Prove2me | Theorems.hex_b9.hex_7c.Thm_Kisage_protocol_init_invariant
-- name    : Kisage.protocol_init_invariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:01:24.141161+00:00
-- url     : https://prove2.me/theorems/b97cf18c-880d-4e78-97c4-e5fe0cd951d0
-- title:
--   Kisage: protocol init invariant
-- statement:
--   The Kisage construction uses the protocol init invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L383-L384
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L383-L384

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol
set_option autoImplicit true
open Kisage

theorem Kisage.protocol_init_invariant : ProtocolInvariant initProtocolState := by sorry
