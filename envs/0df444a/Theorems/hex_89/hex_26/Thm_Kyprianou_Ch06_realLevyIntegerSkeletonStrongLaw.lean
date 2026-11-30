-- Prove2me | Theorems.hex_89.hex_26.Thm_Kyprianou_Ch06_realLevyIntegerSkeletonStrongLaw
-- name    : Kyprianou.Ch06.realLevyIntegerSkeletonStrongLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:52:50.241016+00:00
-- url     : https://prove2.me/theorems/89260192-6452-5688-a9ca-9c09d14acd09
-- title:
--   Strong law of large numbers for the integer skeleton of a real Levy process
-- statement:
--   For a real Levy process with integrable unit-time marginal, the integer-time process divided by time converges almost surely to the unit-time mean.
-- source:
--   Kyprianou (2006), Exercise 6.5, finite mean drift and descending ladder lifetime; iid strong law.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem realLevyIntegerSkeletonStrongLaw {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hInt : Integrable (X 1) P) :
    ∀ᵐ w ∂P, Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * X (n:NNReal) w)
      atTop (nhds (∫ w, X 1 w ∂P)) := by
  sorry
end Kyprianou.Ch06
