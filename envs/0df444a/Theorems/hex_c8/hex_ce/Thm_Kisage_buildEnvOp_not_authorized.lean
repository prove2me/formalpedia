-- Prove2me | Theorems.hex_c8.hex_ce.Thm_Kisage_buildEnvOp_not_authorized
-- name    : Kisage.buildEnvOp_not_authorized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:01:03.02718+00:00
-- url     : https://prove2.me/theorems/c8ce159e-99ed-4981-9c5a-8fbc6339fcf3
-- title:
--   Kisage: build Env Op not authorized
-- statement:
--   Helper lemma: when `dec ≠ .authorized`, `buildEnvOp` is `none`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L14-L19
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L14-L19

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.buildEnvOp_not_authorized
    (path : PathID) (dec : DecisionKind) (act : ActionKind)
    (declared : Option Value) (virtualOwner : Option OwnerEntry) (obs : Observed)
    (hNotAuth : dec ≠ .authorized) :
    buildEnvOp path dec act declared virtualOwner obs = none := by sorry
