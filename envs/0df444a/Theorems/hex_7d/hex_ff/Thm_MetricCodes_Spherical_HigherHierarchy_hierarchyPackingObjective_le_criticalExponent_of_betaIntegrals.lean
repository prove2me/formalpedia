-- Prove2me | Theorems.hex_7d.hex_ff.Thm_MetricCodes_Spherical_HigherHierarchy_hierarchyPackingObjective_le_criticalExponent_of_betaIntegrals
-- name    : MetricCodes.Spherical.HigherHierarchy.hierarchyPackingObjective_le_criticalExponent_of_betaIntegrals
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:35.827193+00:00
-- url     : https://prove2.me/theorems/7dffc6e3-4048-4696-9e7d-4f56b07a64a8
-- title:
--   MetricCodes.Spherical.HigherHierarchy.hierarchyPackingObjective_le_criticalExponent_of_betaIntegrals
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option autoImplicit false
open MetricCodes
open MetricCodes.Spherical
open MetricCodes.Spherical.HigherHierarchy
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

theorem MetricCodes.Spherical.HigherHierarchy.hierarchyPackingObjective_le_criticalExponent_of_betaIntegrals
    {r : ℕ} {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b)
    (hlogMoment :
      (∫ t : ℝ, Real.log t ∂Entropy.comparisonMeasure) = -2)
    (harcsine : ∀ x : ℝ, 0 ≤ x →
      (∫ t : ℝ, t / (t + x) ∂Entropy.arcsineMeasure) =
        1 - Real.sqrt (x / (x + 1 / 4)))
    (hcomparison : ∀ u : ℝ, 0 ≤ u →
      (∫ t : ℝ,
        stieltjesLogAtom (quadraticCoordinate u) t
          ∂Entropy.comparisonMeasure) =
        2 * Real.log 2 * MetricCodes.sphericalEntropy u) :
    hierarchyPackingObjective a b ≤ CohnElkies.criticalBinaryExponent := by sorry
