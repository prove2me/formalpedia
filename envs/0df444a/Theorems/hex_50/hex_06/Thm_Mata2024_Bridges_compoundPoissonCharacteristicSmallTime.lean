-- Prove2me | Theorems.hex_50.hex_06.Thm_Mata2024_Bridges_compoundPoissonCharacteristicSmallTime
-- name    : Mata2024.Bridges.compoundPoissonCharacteristicSmallTime
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:56:05.209024+00:00
-- url     : https://prove2.me/theorems/5006593b-d2b3-59a0-966c-9f6b53401a44
-- title:
--   CompoundPoissonCharacteristicSmallTime
-- statement:
--   The zero-jump event bounds the compound-Poisson characteristic function uniformly to first order in time.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.compoundPoissonCharacteristicSmallTime {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0→Ω→ℝ) (hmX : ∀ t,Measurable (X t)) (h : IsCompoundPoissonProcess P X) :
    ∃ B : ℝ, 0≤B ∧ ∀ (t : ℝ≥0) (ξ : ℝ),
      ‖charFun (P.map (X t)) ξ-1‖ ≤ B*(t:ℝ) := by sorry
