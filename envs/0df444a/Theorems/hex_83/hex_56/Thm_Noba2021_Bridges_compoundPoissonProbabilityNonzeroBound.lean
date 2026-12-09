-- Prove2me | Theorems.hex_83.hex_56.Thm_Noba2021_Bridges_compoundPoissonProbabilityNonzeroBound
-- name    : Noba2021.Bridges.compoundPoissonProbabilityNonzeroBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:48:29.446453+00:00
-- url     : https://prove2.me/theorems/8356b9b7-d8af-5b61-a776-d29da3266580
-- title:
--   Compound Poisson nonzero mass has linear upper bound
-- statement:
--   A nonzero path value requires at least one Poisson arrival.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.compoundPoissonProbabilityNonzeroBound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : IsCompoundPoissonProcess P X) :
    ∃ B : ℝ≥0, ∀ t : ℝ≥0, P {ω | X t ω ≠ 0} ≤ (B:ℝ≥0∞)*(t:ℝ≥0∞) := by sorry
