-- Prove2me | Theorems.hex_79.hex_e6.Thm_Kisage_theorem9_explicit_resolution_safety
-- name    : Kisage.theorem9_explicit_resolution_safety
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:48:31.342423+00:00
-- url     : https://prove2.me/theorems/79e67ab0-4196-5542-9599-9882a9a201ba
-- title:
--   Kisage: theorem9 explicit resolution safety
-- statement:
--   **Theorem 9 (Explicit Resolution Safety, ADR 0005 §3.1 #9)**:
--       Explicit resolution (`adopt` / `release`) never emits environment changes (`envChanges = []`),
--       only targets `req.path`, leaves `nextOwner = req.owner` when rejected, and when accepted:
--       1. requires `Own + Resolve` permissions (`permOwnResolve`),
--       2. never hijacks foreign ownership or overrides a pending intent, and
--       3. never produces `Origin.created`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L673-L758
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L673-L758

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.theorem9_explicit_resolution_safety
    (req : ResolutionRequest) :
    let res := planExplicitResolution req
    res.envChanges = [] ∧
    res.targetPath = req.path ∧
    (res.accepted = false → res.nextOwner = req.owner) ∧
    (res.accepted = true →
      PermSet.allows req.granted permOwnResolve = true ∧
      (∀ e, req.owner = some e → (e.manager != req.actor) = false ∧ e.pending.isSome = false) ∧
      (∀ e', res.nextOwner = some e' → e'.origin = .modified ∧ e'.manager = req.actor)) := by sorry
