-- Prove2me | Theorems.hex_b7.hex_b3.Thm_Kisage_theorem1c_ownership_update_self_manager
-- name    : Kisage.theorem1c_ownership_update_self_manager
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:08:10.021851+00:00
-- url     : https://prove2.me/theorems/b7b34706-c066-5b48-a2ab-354e98db0934
-- title:
--   Kisage: theorem1c ownership update self manager
-- statement:
--   **Theorem 1c (No Foreign Manager Fabrication in `OwnershipUpdate`, ADR 0002 §2, ADR 0005 §3.1 #1)**:
--       Whenever `planPath` emits `OwnershipUpdate.upsert p entry createsPending`, `entry.manager = inp.actor`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L810-L822
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L810-L822

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.theorem1c_ownership_update_self_manager
    (inp : PathInput) (mode : Mode) (p : PathID) (entry : OwnerEntry) (createsPending : Bool)
    (hUpd : (planPath inp mode).ownershipUpdate = some (.upsert p entry createsPending)) :
    entry.manager = inp.actor := by sorry
