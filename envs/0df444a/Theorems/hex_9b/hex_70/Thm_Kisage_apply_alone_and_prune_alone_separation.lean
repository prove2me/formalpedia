-- Prove2me | Theorems.hex_9b.hex_70.Thm_Kisage_apply_alone_and_prune_alone_separation
-- name    : Kisage.apply_alone_and_prune_alone_separation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:34:29.950515+00:00
-- url     : https://prove2.me/theorems/9b707195-8f26-45b8-9a63-fddac7293e9d
-- title:
--   Kisage: apply alone and prune alone separation
-- statement:
--   **Non-Convergence of `Apply` Alone on Retired `Created` and `Prune` Alone on `Apply` Work (ADR 0005 §3.3, Counterexample #29)**:
--       1. A retired `Created` leaf with `obs = .presentLeaf val` remains un-converged (`isMatchA = false`, `pathRank = 2`) after `Mode.apply` (`PruneRequired`, `K604`).
--       2. An unowned declared `Absent` leaf or a retired `Modified` leaf remains un-converged (`isMatchA = false`) after `Mode.prune`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Convergence.lean#L242-L268
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Convergence.lean#L242-L268

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_7b.hex_ce.Def_Kisage_Convergence
set_option autoImplicit true
open Kisage

theorem Kisage.apply_alone_and_prune_alone_separation
    (path : PathID) (actor : ActorID) (val : Value) :
    let retCreated : PathInput := {
      path := path, actor := actor, declared := none, obs := .presentLeaf val, anc := .clear,
      owner := some { manager := actor, origin := .created, lastApplied := val, pending := none },
      granted := permRegular
    }
    let declCreate : PathInput := {
      path := path, actor := actor, declared := some val, obs := .absent, anc := .clear,
      owner := none, granted := permRegular
    }
    let retModified : PathInput := {
      path := path, actor := actor, declared := none, obs := .presentLeaf val, anc := .clear,
      owner := some { manager := actor, origin := .modified, lastApplied := val, pending := none },
      granted := permRegular
    }
    let afterApplyOnCreated := executeStableStep retCreated .apply
    let afterPruneOnCreate := executeStableStep declCreate .prune
    let afterPruneOnModified := executeStableStep retModified .prune
    (planPath retCreated .apply).selection = .deferred ∧
    isMatchA actor afterApplyOnCreated.declared afterApplyOnCreated.obs afterApplyOnCreated.owner = false ∧
    pathRank actor afterApplyOnCreated.declared afterApplyOnCreated.obs afterApplyOnCreated.owner = 2 ∧
    isMatchA actor afterPruneOnCreate.declared afterPruneOnCreate.obs afterPruneOnCreate.owner = false ∧
    isMatchA actor afterPruneOnModified.declared afterPruneOnModified.obs afterPruneOnModified.owner = false := by sorry
