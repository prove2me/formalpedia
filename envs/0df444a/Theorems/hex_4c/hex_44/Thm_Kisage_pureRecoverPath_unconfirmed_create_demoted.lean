-- Prove2me | Theorems.hex_4c.hex_44.Thm_Kisage_pureRecoverPath_unconfirmed_create_demoted
-- name    : Kisage.pureRecoverPath_unconfirmed_create_demoted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:22:18.916475+00:00
-- url     : https://prove2.me/theorems/4c448e9a-540d-44bf-bbed-a47b2b888094
-- title:
--   Kisage: pure Recover Path unconfirmed create demoted
-- statement:
--   **Unverified Creation Non-Promotion in `PureRecover` (ADR 0004 §3 rule 2, Counterexamples #6, #27)**:
--       When recovering an in-flight creation (`pend.previousEntry = none`), any settled `virtualOwner`
--       produced by `pureRecoverPath` is conservatively demoted to `Origin.modified` (never `Origin.created`).
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Recover.lean#L110-L167
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Recover.lean#L110-L167

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
set_option autoImplicit true
open Kisage

theorem Kisage.pureRecoverPath_unconfirmed_create_demoted
    (actor : ActorID) (e e' : OwnerEntry) (pend : PendingIntent)
    (obs : Observed) (anc : AncestorStatus) (granted : PermSet)
    (hPend : e.pending = some pend)
    (hPrev : pend.previousEntry = none)
    (hVirt : (pureRecoverPath actor (some e) obs anc granted).virtualOwner = some e')
    (hSettled : e'.pending = none) :
    e'.origin = .modified := by sorry
