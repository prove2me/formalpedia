-- Prove2me | Theorems.hex_ac.hex_04.Thm_MetricCodes_Spherical_GeneralSpectral_sphericalCode_bound_of_actual_harmonic_channels
-- name    : MetricCodes.Spherical.GeneralSpectral.sphericalCode_bound_of_actual_harmonic_channels
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:37.266213+00:00
-- url     : https://prove2.me/theorems/ac042d1a-e2c9-4154-83cd-95f4f462841c
-- title:
--   MetricCodes.Spherical.GeneralSpectral.sphericalCode_bound_of_actual_harmonic_channels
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
open MetricCodes
open MetricCodes.Spherical
noncomputable section
open Filter Topology
open scoped BigOperators Nat Topology InnerProductSpace
open MetricCodes.Spherical.GeneralSpectral

theorem MetricCodes.Spherical.GeneralSpectral.sphericalCode_bound_of_actual_harmonic_channels
    {n k L : ℕ} (hn : 3 ≤ n) (hkl : k < L)
    {s : ℝ} (hs : s ≤ 1)
    (hgap : s < SpherePacking.Jacobi.topEigenvalue n k L)
    (C : SpherePacking.SphericalCode n s) :
    (C.points.card : ℝ) ≤
      ((1 - s) /
        (SpherePacking.Jacobi.topEigenvalue n k L - s)) *
        ((SpherePacking.truncatedHarmonicDimension n k L : ℝ) /
          (SpherePacking.Gegenbauer.fibreDimension n k : ℝ)) := by sorry
