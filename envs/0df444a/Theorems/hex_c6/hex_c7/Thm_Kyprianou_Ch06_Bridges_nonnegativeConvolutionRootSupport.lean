-- Prove2me | Theorems.hex_c6.hex_c7.Thm_Kyprianou_Ch06_Bridges_nonnegativeConvolutionRootSupport
-- name    : Kyprianou.Ch06.Bridges.nonnegativeConvolutionRootSupport
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:08:17.93133+00:00
-- url     : https://prove2.me/theorems/c6c7242c-67c8-58aa-8730-ea4adb35e1f4
-- title:
--   Nonnegative convolution-root support
-- statement:
--   If the sum of independent identically distributed spatial coordinates is almost surely nonnegative, each coordinate is almost surely nonnegative. Otherwise the product of the negative-coordinate event has positive measure.
-- source:
--   Kyprianou (2006), Chapter 6

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open MeasureTheory Set
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- An iid convolution root of a law supported on the nonnegative spatial
half-line must itself be supported on that half-line. -/
theorem Kyprianou.Ch06.Bridges.nonnegativeConvolutionRootSupport (n : Nat) (hn : 0 < n)
    (nu : Measure (NNReal × Real)) [IsProbabilityMeasure nu]
    (h : ∀ᵐ x : Fin n → NNReal × Real ∂Measure.pi (fun _ => nu),
      0 ≤ ∑ i, (x i).2) :
    ∀ᵐ z ∂nu, 0 ≤ z.2 := by
  sorry
