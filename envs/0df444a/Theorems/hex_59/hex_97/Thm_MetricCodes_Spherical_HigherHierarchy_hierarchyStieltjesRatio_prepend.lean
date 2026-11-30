-- Prove2me | Theorems.hex_59.hex_97.Thm_MetricCodes_Spherical_HigherHierarchy_hierarchyStieltjesRatio_prepend
-- name    : MetricCodes.Spherical.HigherHierarchy.hierarchyStieltjesRatio_prepend
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:49.086537+00:00
-- url     : https://prove2.me/theorems/5997b3fb-9b93-4489-b6c5-1c975df9497f
-- title:
--   MetricCodes.Spherical.HigherHierarchy.hierarchyStieltjesRatio_prepend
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
set_option autoImplicit false
set_option maxHeartbeats 4000000
open scoped BigOperators

theorem MetricCodes.Spherical.HigherHierarchy.hierarchyStieltjesRatio_prepend {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (u v t : ℝ) :
    hierarchyStieltjesRatio (prependAmbient u a)
      (prependStabilizer v b) t =
        (t + quadraticCoordinate v) / (t + quadraticCoordinate u) *
          hierarchyStieltjesRatio a b t := by sorry
