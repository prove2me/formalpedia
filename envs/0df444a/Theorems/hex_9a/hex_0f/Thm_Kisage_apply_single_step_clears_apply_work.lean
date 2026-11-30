-- Prove2me | Theorems.hex_9a.hex_0f.Thm_Kisage_apply_single_step_clears_apply_work
-- name    : Kisage.apply_single_step_clears_apply_work
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:32:55.943838+00:00
-- url     : https://prove2.me/theorems/9a0ffbde-2fea-4b83-b2aa-6bdfb171d99b
-- title:
--   Kisage: apply single step clears apply work
-- statement:
--   **Single-Step `Apply` Convergence Theorem (ADR 0005 §3.3)**:
--       For any independent `ApplyReadyLeaf` (no `DeferredUntilRelease` or retired `Created` leaf remaining
--       in the environment), a single `Mode.apply` execution reaches `isMatchA = true` and `pathRank = 0`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Convergence.lean#L133-L171
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Convergence.lean#L133-L171

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_7b.hex_ce.Def_Kisage_Convergence
set_option autoImplicit true
open Kisage

theorem Kisage.apply_single_step_clears_apply_work
    {path : PathID} {actor : ActorID} {inp : PathInput}
    (hReady : ApplyReadyLeaf path actor inp) :
    let after := executeStableStep inp .apply
    isMatchA after.actor after.declared after.obs after.owner = true ∧
    pathRank after.actor after.declared after.obs after.owner = 0 := by sorry
