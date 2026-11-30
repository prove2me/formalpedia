-- Prove2me | Theorems.hex_91.hex_70.Thm_Kisage_theorem5_no_overwrite_drift_deleted
-- name    : Kisage.theorem5_no_overwrite_drift_deleted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:30:24.282097+00:00
-- url     : https://prove2.me/theorems/9170e627-9a10-4738-91c0-426ec5a66cee
-- title:
--   Kisage: theorem5 no overwrite drift deleted
-- statement:
--   **Theorem 5c (No Silent Recreation on `DriftDeleted`, ADR 0005 §3.1 #5, Counterexample #22)**:
--       If a declared path (`inp.declared = some desired`) is self-owned (`virtualOwner = some e`)
--       and observed as `Absent` (`inp.obs = .absent`), `planPath` never recreates the value or modifies ownership.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L525-L568
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L525-L568

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.theorem5_no_overwrite_drift_deleted
    (inp : PathInput) (mode : Mode) (desired : Value) (e : OwnerEntry)
    (hDecl : inp.declared = some desired)
    (hOwner : (planPath inp mode).recovery.virtualOwner = some e)
    (hObs : inp.obs = .absent) :
    (planPath inp mode).envOp = none ∧
    (planPath inp mode).metadataCandidate = none ∧
    (planPath inp mode).ownershipUpdate = none := by sorry
