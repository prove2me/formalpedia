-- Prove2me | Theorems.hex_5e.hex_06.Thm_Kisage_theorem1_recovery_scope_and_frame
-- name    : Kisage.theorem1_recovery_scope_and_frame
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:42:01.780538+00:00
-- url     : https://prove2.me/theorems/5e067c4d-9e07-4fe9-915a-80874568dc85
-- title:
--   Kisage: theorem1 recovery scope and frame
-- statement:
--   **Theorem 1a (Recovery Scope & Domain Bound, ADR 0005 §3.1 #1)**:
--       `PureRecover` authorizes a candidate only when `PermSet.allows granted permOwn = true`
--       and the entry belongs to `dom(σ_A)` (`owner = some e`, `(e.manager != actor) = false`, `e.pending.isSome`).
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L88-L113
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L88-L113

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.theorem1_recovery_scope_and_frame
    (actor : ActorID) (owner : Option OwnerEntry) (obs : Observed) (anc : AncestorStatus) (granted : PermSet)
    (hAuth : (pureRecoverPath actor owner obs anc granted).authorized = true) :
    PermSet.allows granted permOwn = true ∧
    ∃ e, owner = some e ∧ (e.manager != actor) = false ∧ e.pending.isSome = true := by sorry
