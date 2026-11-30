-- Prove2me | Theorems.hex_b6.hex_92.Thm_MetricCodes_Spherical_HigherHierarchy_Interlacing_quadratic_phase_interval
-- name    : MetricCodes.Spherical.HigherHierarchy.Interlacing.quadratic_phase_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:49.086537+00:00
-- url     : https://prove2.me/theorems/b692935c-d62c-4dbb-b080-769849bf56d9
-- title:
--   MetricCodes.Spherical.HigherHierarchy.Interlacing.quadratic_phase_interval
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
open MeasureTheory
open scoped BigOperators Interval

theorem MetricCodes.Spherical.HigherHierarchy.Interlacing.quadratic_phase_interval {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (i : Fin r) :
    quadraticCoordinate (b i) < quadraticCoordinate (a i.castSucc) := by sorry
