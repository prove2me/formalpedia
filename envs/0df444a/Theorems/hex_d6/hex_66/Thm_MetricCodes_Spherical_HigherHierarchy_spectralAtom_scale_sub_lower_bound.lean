-- Prove2me | Theorems.hex_d6.hex_66.Thm_MetricCodes_Spherical_HigherHierarchy_spectralAtom_scale_sub_lower_bound
-- name    : MetricCodes.Spherical.HigherHierarchy.spectralAtom_scale_sub_lower_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:39.191578+00:00
-- url     : https://prove2.me/theorems/d6668c7e-819a-40aa-a217-ad6879687b68
-- title:
--   MetricCodes.Spherical.HigherHierarchy.spectralAtom_scale_sub_lower_bound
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

theorem MetricCodes.Spherical.HigherHierarchy.spectralAtom_scale_sub_lower_bound {c u : ℝ}
    (hc : 1 ≤ c) (hc' : c ≤ 2) (hu : 0 ≤ u) :
    quadraticCoordinate u * (c - 1) /
        ((1 + 8 * quadraticCoordinate u) *
          (1 + 4 * quadraticCoordinate u)) ≤
      spectralAtom (scaleCoordinate c u) - spectralAtom u := by sorry
