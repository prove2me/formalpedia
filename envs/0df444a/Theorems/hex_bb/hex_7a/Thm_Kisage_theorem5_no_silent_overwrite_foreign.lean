-- Prove2me | Theorems.hex_bb.hex_7a.Thm_Kisage_theorem5_no_silent_overwrite_foreign
-- name    : Kisage.theorem5_no_silent_overwrite_foreign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:30:36.674672+00:00
-- url     : https://prove2.me/theorems/bb7a41aa-d094-4a00-8169-1f7615549aa2
-- title:
--   Kisage: theorem5 no silent overwrite foreign
-- statement:
--   **Theorem 5a (No Silent Overwrite of Foreign Ownership, ADR 0005 §3.1 #5)**:
--       If a path is owned by a foreign actor (`(e.manager != inp.actor) = true`), `planPath` emits no `envOp` or `ownershipUpdate`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L415-L443
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L415-L443

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.theorem5_no_silent_overwrite_foreign
    (inp : PathInput) (mode : Mode) (e : OwnerEntry)
    (hOwner : (planPath inp mode).recovery.virtualOwner = some e)
    (hForeign : (e.manager != inp.actor) = true) :
    (planPath inp mode).envOp = none ∧ (planPath inp mode).ownershipUpdate = none := by sorry
