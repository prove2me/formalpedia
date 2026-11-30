-- Prove2me | Theorems.hex_74.hex_37.Thm_Kisage_buildEnvOp_eq_delete_implies
-- name    : Kisage.buildEnvOp_eq_delete_implies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:01:00.599301+00:00
-- url     : https://prove2.me/theorems/7437bd84-3d48-5ef2-b17c-208ec52876ca
-- title:
--   Kisage: build Env Op eq delete implies
-- statement:
--   Helper lemma: `buildEnvOp = some (.delete p v)` implies `dec = .authorized`, `act = .deleteLeaf`, and `declared = none`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L64-L70
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L64-L70

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.buildEnvOp_eq_delete_implies
    (path : PathID) (dec : DecisionKind) (act : ActionKind)
    (declared : Option Value) (virtualOwner : Option OwnerEntry) (obs : Observed)
    (p : PathID) (v : Value)
    (hDel : buildEnvOp path dec act declared virtualOwner obs = some (.delete p v)) :
    dec = .authorized ∧ act = .deleteLeaf ∧ declared = none := by sorry
