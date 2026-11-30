-- Prove2me | Theorems.hex_4e.hex_48.Thm_Kisage_authorizeSelection_eq_authorized
-- name    : Kisage.authorizeSelection_eq_authorized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:01:01.864603+00:00
-- url     : https://prove2.me/theorems/4e48c70a-01cd-464a-bcf6-6e29989a9a2c
-- title:
--   Kisage: authorize Selection eq authorized
-- statement:
--   Helper lemma: when `authorizeSelection sel reqPerms granted = .authorized`, `sel = .candidate` and `PermSet.allows granted reqPerms = true`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L73-L83
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L73-L83

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.authorizeSelection_eq_authorized
    (sel : SelectionKind) (reqPerms granted : PermSet)
    (hAuth : authorizeSelection sel reqPerms granted = .authorized) :
    sel = .candidate ∧ PermSet.allows granted reqPerms = true := by sorry
