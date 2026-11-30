-- Prove2me | Theorems.hex_5d.hex_ff.Thm_Kisage_theorem8_deferred_perm_free
-- name    : Kisage.theorem8_deferred_perm_free
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:48:37.744399+00:00
-- url     : https://prove2.me/theorems/5dff9250-961a-4e67-b79b-b0e967555456
-- title:
--   Kisage: theorem8 deferred perm free
-- statement:
--   **Theorem 8b (`Deferred` and `NoOp` Never Require Execution Permissions, ADR 0005 §3.1 #8, Counterexample #39)**:
--       Paths selected as `.deferred` or `.noOp` never produce `.policyDenied`, regardless of `granted` permissions.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L661-L665
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L661-L665

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.theorem8_deferred_perm_free
    (sel : SelectionKind) (reqPerms granted : PermSet)
    (hSel : sel = .deferred ∨ sel = .noOp) :
    authorizeSelection sel reqPerms granted ≠ .policyDenied := by sorry
