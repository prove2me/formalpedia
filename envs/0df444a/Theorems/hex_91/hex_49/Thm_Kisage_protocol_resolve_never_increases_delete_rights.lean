-- Prove2me | Theorems.hex_91.hex_49.Thm_Kisage_protocol_resolve_never_increases_delete_rights
-- name    : Kisage.protocol_resolve_never_increases_delete_rights
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:22:44.043822+00:00
-- url     : https://prove2.me/theorems/91493c1e-d885-4e9b-b92d-f3ee7455c500
-- title:
--   Kisage: protocol resolve never increases delete rights
-- statement:
--   The Kisage construction uses the protocol resolve never increases delete rights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L540-L544
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L540-L544

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol
set_option autoImplicit true
open Kisage

theorem Kisage.protocol_resolve_never_increases_delete_rights {s s' : ProtocolState} {lbl : StepLabel}
    (h : Step s lbl s')
    (hResolve : (∃ a v p, lbl = .adopt a v p) ∨ (∃ a p, lbl = .release a p)) :
    ∀ e, s'.storeEntry = some e → e.origin = .modified ∧ e.pending = none := by sorry
