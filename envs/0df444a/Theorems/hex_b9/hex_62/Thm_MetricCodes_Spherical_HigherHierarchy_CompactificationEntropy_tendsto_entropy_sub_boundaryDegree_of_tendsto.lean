-- Prove2me | Theorems.hex_b9.hex_62.Thm_MetricCodes_Spherical_HigherHierarchy_CompactificationEntropy_tendsto_entropy_sub_boundaryDegree_of_tendsto
-- name    : MetricCodes.Spherical.HigherHierarchy.CompactificationEntropy.tendsto_entropy_sub_boundaryDegree_of_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:52.737619+00:00
-- url     : https://prove2.me/theorems/b96286ec-33a5-4006-91cc-d3446d14bdb5
-- title:
--   MetricCodes.Spherical.HigherHierarchy.CompactificationEntropy.tendsto_entropy_sub_boundaryDegree_of_tendsto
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
open scoped Topology
open MetricCodes.Spherical.HigherHierarchy.CompactificationEntropy

theorem MetricCodes.Spherical.HigherHierarchy.CompactificationEntropy.tendsto_entropy_sub_boundaryDegree_of_tendsto
    {u a : ℕ → ℝ} {s : ℝ} (_hs : 0 < s) (hs' : s < 1)
    (hu : Tendsto u atTop (𝓝 s))
    (ha : Tendsto a atTop atTop) :
    Tendsto (fun n =>
      MetricCodes.sphericalEntropy (a n) -
        MetricCodes.sphericalEntropy
          (MetricCodes.Spherical.boundaryDegree (u n) (a n)))
      atTop (𝓝 (-(1 / 2 : ℝ) * Real.logb 2 (1 - s))) := by sorry
