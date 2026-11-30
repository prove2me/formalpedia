-- Prove2me | Theorems.hex_68.hex_ba.Thm_MetricCodes_Spherical_HigherHierarchy_tendsto_Phi_prepend_scale
-- name    : MetricCodes.Spherical.HigherHierarchy.tendsto_Phi_prepend_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:42.425795+00:00
-- url     : https://prove2.me/theorems/68baada9-e145-4764-ae4c-0357fc93ad4b
-- title:
--   MetricCodes.Spherical.HigherHierarchy.tendsto_Phi_prepend_scale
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
open MetricCodes.Spherical
open MetricCodes.Spherical.HigherHierarchy
noncomputable section
open Filter Topology
open scoped BigOperators Topology

theorem MetricCodes.Spherical.HigherHierarchy.tendsto_Phi_prepend_scale {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ =>
      Phi (prependAmbient u a)
        (prependStabilizer (scaleCoordinate (c ^ 2) u) b))
      atTop (𝓝 (Phi a b - Real.logb 2 c)) := by sorry
