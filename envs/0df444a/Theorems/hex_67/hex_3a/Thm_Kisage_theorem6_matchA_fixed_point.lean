-- Prove2me | Theorems.hex_67.hex_3a.Thm_Kisage_theorem6_matchA_fixed_point
-- name    : Kisage.theorem6_matchA_fixed_point
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:46:51.789032+00:00
-- url     : https://prove2.me/theorems/673ab53a-f383-5020-940e-3f67ed5425a5
-- title:
--   Kisage: theorem6 match A fixed point
-- statement:
--   **Theorem 6 (`Match_A` Fixed-Point Property, ADR 0005 §3.1 #6)**:
--       When a declared path is already converged (`obs = .presentLeaf desired`, `anc = .clear`,
--       `overlap = .none`, self-owned with `lastApplied = desired` and `pending = none`),
--       both `Mode.apply` and `Mode.prune` emit `decision = .noOp` and zero operations/updates.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L617-L636
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L617-L636

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.theorem6_matchA_fixed_point
    (path : PathID) (actor : ActorID) (val : Value) (orig : Origin) (granted : PermSet) (mode : Mode) :
    let inp : PathInput := {
      path := path
      actor := actor
      declared := some val
      obs := .presentLeaf val
      anc := .clear
      owner := some { manager := actor, origin := orig, lastApplied := val, pending := none }
      granted := granted
      overlap := .none
      hasUnresolvedSelfPending := false
    }
    (planPath inp mode).decision = .noOp ∧
    (planPath inp mode).envOp = none ∧
    (planPath inp mode).metadataCandidate = none ∧
    (planPath inp mode).ownershipUpdate = none := by sorry
