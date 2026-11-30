-- Prove2me | Theorems.hex_99.hex_d0.Thm_Kisage_progress_step_strict_rank_decrease
-- name    : Kisage.progress_step_strict_rank_decrease
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:34:31.158354+00:00
-- url     : https://prove2.me/theorems/99d037b8-620a-5138-98e9-f15c1bd8567c
-- title:
--   Kisage: progress step strict rank decrease
-- statement:
--   **Progress Step Strict Rank Decrease and Converged Stutter Theorem (ADR 0005 §3.3)**:
--       Every productive reconciliation step on an un-converged path strictly decreases `pathRank`:
--       - Unowned creation (`2 → 0`)
--       - Consistent adoption (`1 → 0`)
--       - Retired `Modified` unmanagement (`1 → 0`)
--       - Retired `Created` deletion in `prune` (`2 → 0`)
--       While a converged path (`isMatchA = true`) stutters at `pathRank = 0`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Convergence.lean#L317-L355
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Convergence.lean#L317-L355

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_7b.hex_ce.Def_Kisage_Convergence
set_option autoImplicit true
open Kisage

theorem Kisage.progress_step_strict_rank_decrease
    (path : PathID) (actor : ActorID) (val : Value) :
    let createInp : PathInput := {
      path := path, actor := actor, declared := some val, obs := .absent, anc := .clear,
      owner := none, granted := permRegular
    }
    let adoptInp : PathInput := {
      path := path, actor := actor, declared := some val, obs := .presentLeaf val, anc := .clear,
      owner := none, granted := permRegular
    }
    let unmanageInp : PathInput := {
      path := path, actor := actor, declared := none, obs := .presentLeaf val, anc := .clear,
      owner := some { manager := actor, origin := .modified, lastApplied := val, pending := none },
      granted := permRegular
    }
    let pruneInp : PathInput := {
      path := path, actor := actor, declared := none, obs := .presentLeaf val, anc := .clear,
      owner := some { manager := actor, origin := .created, lastApplied := val, pending := none },
      granted := permRegular
    }
    let convergedInp : PathInput := {
      path := path, actor := actor, declared := some val, obs := .presentLeaf val, anc := .clear,
      owner := some { manager := actor, origin := .created, lastApplied := val, pending := none },
      granted := permRegular
    }
    pathRank actor createInp.declared (executeStableStep createInp .apply).obs (executeStableStep createInp .apply).owner <
      pathRank actor createInp.declared createInp.obs createInp.owner ∧
    pathRank actor adoptInp.declared (executeStableStep adoptInp .apply).obs (executeStableStep adoptInp .apply).owner <
      pathRank actor adoptInp.declared adoptInp.obs adoptInp.owner ∧
    pathRank actor unmanageInp.declared (executeStableStep unmanageInp .apply).obs (executeStableStep unmanageInp .apply).owner <
      pathRank actor unmanageInp.declared unmanageInp.obs unmanageInp.owner ∧
    pathRank actor pruneInp.declared (executeStableStep pruneInp .prune).obs (executeStableStep pruneInp .prune).owner <
      pathRank actor pruneInp.declared pruneInp.obs pruneInp.owner ∧
    pathRank actor convergedInp.declared (executeStableStep convergedInp .apply).obs (executeStableStep convergedInp .apply).owner =
      pathRank actor convergedInp.declared convergedInp.obs convergedInp.owner := by sorry
