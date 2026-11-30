-- Prove2me | Theorems.hex_87.hex_a3.Thm_Kisage_theorem5_no_overwrite_unowned_conflict
-- name    : Kisage.theorem5_no_overwrite_unowned_conflict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:46:41.278036+00:00
-- url     : https://prove2.me/theorems/87a3b822-d20a-5603-8390-e4f4e37e1108
-- title:
--   Kisage: theorem5 no overwrite unowned conflict
-- statement:
--   **Theorem 5d (No Silent Overwrite of Unowned Conflicting Leaf `K206`, ADR 0005 §3.1 #5, Counterexample #37)**:
--       If an unowned declared path (`virtualOwner = none`, `inp.declared = some desired`) has an existing
--       leaf value `actual` with `(actual == desired) = false`, `planPath` emits no `envOp`, `metadataCandidate`, or `ownershipUpdate`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L573-L611
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L573-L611

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.theorem5_no_overwrite_unowned_conflict
    (inp : PathInput) (mode : Mode) (desired actual : Value)
    (hDecl : inp.declared = some desired)
    (hOwner : (planPath inp mode).recovery.virtualOwner = none)
    (hObs : inp.obs = .presentLeaf actual)
    (hMismatch : (actual == desired) = false) :
    (planPath inp mode).envOp = none ∧
    (planPath inp mode).metadataCandidate = none ∧
    (planPath inp mode).ownershipUpdate = none := by sorry
