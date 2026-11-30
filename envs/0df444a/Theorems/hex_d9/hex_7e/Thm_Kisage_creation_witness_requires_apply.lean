-- Prove2me | Theorems.hex_d9.hex_7e.Thm_Kisage_creation_witness_requires_apply
-- name    : Kisage.creation_witness_requires_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:01:59.931829+00:00
-- url     : https://prove2.me/theorems/d97eea2f-07cf-4e99-afe6-06dedf31a402
-- title:
--   Kisage: creation witness requires apply
-- statement:
--   A new creation witness is issued only by an actual conditional Absent → Leaf apply.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L460-L468
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L460-L468

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol
set_option autoImplicit true
open Kisage

theorem Kisage.creation_witness_requires_apply {s s' : ProtocolState} {lbl : StepLabel}
    (h : Step s lbl s') (actor : ActorID)
    (hNew : s'.createdSessionWitness = some actor)
    (hChanged : s.createdSessionWitness ≠ some actor) :
    ∃ path target, lbl = .providerApply (.create path actor target) ∧
      s.visibleEnv = .absent ∧ s'.visibleEnv = .presentLeaf target := by sorry
