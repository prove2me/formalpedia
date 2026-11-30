-- Prove2me | Theorems.hex_64.hex_95.Thm_MetricCodes_HigherProjectionGraph_Data_remainderFeature_inner
-- name    : MetricCodes.HigherProjectionGraph.Data.remainderFeature_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:54.32227+00:00
-- url     : https://prove2.me/theorems/64957ad8-7ed7-4f58-9581-c4006610b1b1
-- title:
--   MetricCodes.HigherProjectionGraph.Data.remainderFeature_inner
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option autoImplicit false
open MetricCodes
noncomputable section
open scoped BigOperators Matrix InnerProductSpace
open MetricCodes.HigherProjectionGraph
variable {I X : Type*} [Fintype I] [DecidableEq I]
open MetricCodes.HigherProjectionGraph.Data
variable {D d Q : ℕ} (A : Data I X D d Q)

theorem MetricCodes.HigherProjectionGraph.Data.remainderFeature_inner [Nonempty I] (x y : X) :
    ⟪A.remainderFeature x, A.remainderFeature y⟫_ℝ =
      (A.correlation x y - A.eigenvalue) *
        (A.projectionFamily).overlap x y := by sorry
