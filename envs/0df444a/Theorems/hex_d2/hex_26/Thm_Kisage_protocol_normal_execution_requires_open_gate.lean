-- Prove2me | Theorems.hex_d2.hex_26.Thm_Kisage_protocol_normal_execution_requires_open_gate
-- name    : Kisage.protocol_normal_execution_requires_open_gate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:41:10.166974+00:00
-- url     : https://prove2.me/theorems/d226dbfb-fe4b-4780-b970-ca2118405684
-- title:
--   Kisage: protocol normal execution requires open gate
-- statement:
--   Actual Gate state, rather than a flag reset by every transition, controls mutation.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L532-L534
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L532-L534

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol
set_option autoImplicit true
open Kisage

theorem Kisage.protocol_normal_execution_requires_open_gate {s s' : ProtocolState} {lbl : StepLabel}
    (h : Step s lbl s') (hNormal : lbl.isNormalExecution = true) : s.gate.blocked = false := by sorry
