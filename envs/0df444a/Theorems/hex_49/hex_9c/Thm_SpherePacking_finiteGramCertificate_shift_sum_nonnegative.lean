-- Prove2me | Theorems.hex_49.hex_9c.Thm_SpherePacking_finiteGramCertificate_shift_sum_nonnegative
-- name    : SpherePacking.finiteGramCertificate_shift_sum_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:37.266213+00:00
-- url     : https://prove2.me/theorems/499c3514-0134-46c9-afee-d99df635527b
-- title:
--   SpherePacking.finiteGramCertificate_shift_sum_nonnegative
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
open SpherePacking
noncomputable section
set_option autoImplicit false
open Filter
open scoped BigOperators InnerProductSpace

theorem SpherePacking.finiteGramCertificate_shift_sum_nonnegative
    {n k L : ℕ} {s : ℝ}
    (certificate : FiniteGramCertificate n k L)
    (C : SphericalCode n s) :
    0 ≤ ∑ x ∈ C.points, ∑ y ∈ C.points,
      (⟪x, y⟫_ℝ - Jacobi.topEigenvalue n k L) *
        isometricPackingKernel certificate.fibre x y := by sorry
