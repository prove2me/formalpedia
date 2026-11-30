-- Prove2me | Theorems.hex_87.hex_6f.Thm_Kisage_apply_then_prune_finite_convergence
-- name    : Kisage.apply_then_prune_finite_convergence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:33:49.398167+00:00
-- url     : https://prove2.me/theorems/876f4fb8-567b-5908-9ee9-abd8f3458b07
-- title:
--   Kisage: apply then prune finite convergence
-- statement:
--   **Two-Step `apply → prune` Finite-Execution Convergence Theorem (ADR 0005 §3.3)**:
--       Under fixed declaration, `permRegular` (`Set + Delete + Own`), available observations,
--       no conflicts/migrations, and successful Provider/Store execution, every independent
--       `ReconcilableLeaf` reaches `isMatchA = true` (`pathRank = 0`) after `apply` followed by `prune`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Convergence.lean#L190-L237
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Convergence.lean#L190-L237

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_7b.hex_ce.Def_Kisage_Convergence
set_option autoImplicit true
open Kisage

theorem Kisage.apply_then_prune_finite_convergence
    {path : PathID} {actor : ActorID} {inp : PathInput}
    (hLeaf : ReconcilableLeaf path actor inp) :
    let step1 := executeStableStep inp .apply
    let step2 := executeStableStep step1 .prune
    isMatchA step2.actor step2.declared step2.obs step2.owner = true ∧
    pathRank step2.actor step2.declared step2.obs step2.owner = 0 := by sorry
