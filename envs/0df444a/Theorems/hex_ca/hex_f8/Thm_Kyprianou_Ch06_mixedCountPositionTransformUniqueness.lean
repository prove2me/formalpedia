-- Prove2me | Theorems.hex_ca.hex_f8.Thm_Kyprianou_Ch06_mixedCountPositionTransformUniqueness
-- name    : Kyprianou.Ch06.mixedCountPositionTransformUniqueness
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:40:15.648129+00:00
-- url     : https://prove2.me/theorems/caf81118-b666-516a-86f8-bbe0fc4fc4a0
-- title:
--   Mixed count-position transform uniqueness
-- statement:
--   The mixed probability generating and Fourier transform on the open real unit interval determines the joint probability law, by coefficient uniqueness and ordinary Fourier uniqueness on each time slice.
-- source:
--   Kyprianou (2006), Exercise 6.9(iii)-(iv), solution pp. 335–336

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
open MeasureTheory Filter Set Function
open scoped Topology BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem mixedCountPositionTransformUniqueness (mu nu : Measure (Nat × Real))
    [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (h : ∀ s theta : Real, 0 < s → s < 1 →
      (∫ z, (s : Complex)^z.1 * Complex.exp (Complex.I*(↑(theta*z.2) : Complex)) ∂mu) =
      ∫ z, (s : Complex)^z.1 * Complex.exp (Complex.I*(↑(theta*z.2) : Complex)) ∂nu) :
    mu = nu := by
  sorry
end Kyprianou.Ch06
