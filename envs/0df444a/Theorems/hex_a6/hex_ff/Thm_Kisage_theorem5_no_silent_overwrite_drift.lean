-- Prove2me | Theorems.hex_a6.hex_ff.Thm_Kisage_theorem5_no_silent_overwrite_drift
-- name    : Kisage.theorem5_no_silent_overwrite_drift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:00:49.665175+00:00
-- url     : https://prove2.me/theorems/a6ffbd2c-177c-4fba-ac14-18a1a5b64f5b
-- title:
--   Kisage: theorem5 no silent overwrite drift
-- statement:
--   **Theorem 5b (No Silent Overwrite of Drifted Self-Owned Leaf, ADR 0005 §3.1 #5)**:
--       If a self-owned path (`e.pending = none`) has drifted (`obs = .presentLeaf actual` with `(actual != e.lastApplied) = true`),
--       `planPath` never emits an environment operation (`envOp = none`), and for declared or `Created` paths emits no `ownershipUpdate`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L448-L520
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L448-L520

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.theorem5_no_silent_overwrite_drift
    (inp : PathInput) (mode : Mode) (e : OwnerEntry) (actual : Value)
    (hOwner : (planPath inp mode).recovery.virtualOwner = some e)
    (hSelf : (e.manager != inp.actor) = false)
    (hNoPend : e.pending = none)
    (hObs : inp.obs = .presentLeaf actual)
    (hDrift : (actual != e.lastApplied) = true) :
    (planPath inp mode).envOp = none ∧
    ((inp.declared.isSome = true ∨ e.origin = .created) → (planPath inp mode).ownershipUpdate = none) := by sorry
