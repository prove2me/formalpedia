-- Prove2me | Theorems.hex_be.hex_13.Thm_Kisage_retired_modified_migration_lemma
-- name    : Kisage.retired_modified_migration_lemma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:34:35.025881+00:00
-- url     : https://prove2.me/theorems/be139ed3-0b1e-45dd-84d6-dd804e923263
-- title:
--   Kisage: retired modified migration lemma
-- statement:
--   **`DeferredUntilRelease` Structural Migration Lemma (ADR 0005 §3.3, Counterexamples #20, #49, #55, #56)**:
--       When a retired `Origin = modified` path overlaps a newly declared path:
--       1. In pass 1 (`overlap = .retiredModifiedPendingRelease`), the new path is `.deferred`
--          (`StateClass.deferredUntilRelease`) while the old `Modified` record is unmanaged to `none`.
--       2. If the old `Modified` path has an `Unknown` observation or lacks `Own` permission (#56),
--          `gateBatch` blocks the entire batch (`blocked = true`).
--       3. In pass 2 (after the old `Modified` record is released so `overlap = .none`):
--          - If the external environment has migrated (`obs = .presentLeaf desired`), `apply` converges (`isMatchA = true`).
--          - If the external environment still has the old `Record` structure (`obs = .presentRecord`),
--            `apply` halts with `StateClass.declaredConflict` and `DecisionKind.blocker`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Convergence.lean#L280-L308
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Convergence.lean#L280-L308

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_7b.hex_ce.Def_Kisage_Convergence
set_option autoImplicit true
open Kisage

theorem Kisage.retired_modified_migration_lemma
    (oldPath newPath : PathID) (actor : ActorID) (oldVal desired : Value) :
    let oldInp : PathInput := {
      path := oldPath, actor := actor, declared := none,
      obs := .absent, anc := .clear,
      owner := some { manager := actor, origin := .modified, lastApplied := oldVal, pending := none },
      granted := permRegular, overlap := .none, hasUnresolvedSelfPending := false
    }
    let oldUnknownInp : PathInput := { oldInp with obs := .unknown }
    let oldNoPermInp : PathInput := { oldInp with granted := permNone }
    let newPass1 : PathInput := {
      path := newPath, actor := actor, declared := some desired,
      obs := .presentLeaf desired, anc := .clear, owner := none,
      granted := permRegular, overlap := .retiredModifiedPendingRelease, hasUnresolvedSelfPending := false
    }
    let newPass2Migrated : PathInput := { newPass1 with overlap := .none, obs := .presentLeaf desired }
    let newPass2Unmigrated : PathInput := { newPass1 with overlap := .none, obs := .presentRecord }
    (planPath newPass1 .apply).stateClass = .deferredUntilRelease ∧
    (planPath newPass1 .apply).decision = .deferred ∧
    (executeStableStep oldInp .apply).owner = none ∧
    (gateBatch [planPath oldUnknownInp .apply, planPath newPass1 .apply] false false).blocked = true ∧
    (gateBatch [planPath oldNoPermInp .apply, planPath newPass1 .apply] false false).blocked = true ∧
    isMatchA actor (some desired) (executeStableStep newPass2Migrated .apply).obs (executeStableStep newPass2Migrated .apply).owner = true ∧
    (planPath newPass2Unmigrated .apply).stateClass = .declaredConflict ∧
    (planPath newPass2Unmigrated .apply).decision = .blocker := by sorry
