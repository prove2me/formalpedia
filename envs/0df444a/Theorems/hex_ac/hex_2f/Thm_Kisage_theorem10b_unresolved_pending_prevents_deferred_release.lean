-- Prove2me | Theorems.hex_ac.hex_2f.Thm_Kisage_theorem10b_unresolved_pending_prevents_deferred_release
-- name    : Kisage.theorem10b_unresolved_pending_prevents_deferred_release
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:01:30.209944+00:00
-- url     : https://prove2.me/theorems/ac2facac-e20c-4f71-9aea-c100a27d25e6
-- title:
--   Kisage: theorem10b unresolved pending prevents deferred release
-- statement:
--   **Theorem 10b (Unresolved Self-Pending Preempts `DeferredUntilRelease`, ADR 0003 §1, §4)**:
--       When `hasUnresolvedSelfPending = true` on a declared path with `overlap = .retiredModifiedPendingRelease`
--       and no foreign conflict (`virtualOwner = none`), `classifyPath` returns `.unresolvedPending` and
--       `selectModeKind` returns `.blocker` in both `Apply` and `Prune`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L828-L833
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L828-L833

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.theorem10b_unresolved_pending_prevents_deferred_release
    (actor : ActorID) (desired : Value) (obs : Observed) (anc : AncestorStatus) (mode : Mode) :
    let sc := classifyPath actor (some desired) obs anc none .retiredModifiedPendingRelease true
    sc = .unresolvedPending ∧ selectModeKind sc mode = .blocker := by sorry
