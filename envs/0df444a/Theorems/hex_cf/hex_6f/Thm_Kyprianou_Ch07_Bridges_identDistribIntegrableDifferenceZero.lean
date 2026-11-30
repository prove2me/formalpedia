-- Prove2me | Theorems.hex_cf.hex_6f.Thm_Kyprianou_Ch07_Bridges_identDistribIntegrableDifferenceZero
-- name    : Kyprianou.Ch07.Bridges.identDistribIntegrableDifferenceZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:33:11.815432+00:00
-- url     : https://prove2.me/theorems/cf6f00a0-184c-5420-b3d6-87ba41d0d4e6
-- title:
--   Integrable difference of identically distributed nonnegative variables has zero mean
-- statement:
--   Truncate both variables at a common integer level. Their truncated integrals agree by identical distribution. The truncation difference is bounded in absolute value by the original integrable difference and converges pointwise to it. Dominated convergence therefore gives zero mean for the difference even if the two original means are infinite.
-- source:
--   Kyprianou (2006), Theorem 7.2(iii); stationary future supremum argument.

import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.identDistribIntegrableDifferenceZero {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Z : Omega → Real) (hLaw : IdentDistrib Y Z P P)
    (hY : 0 ≤ᵐ[P] Y) (hZ : 0 ≤ᵐ[P] Z)
    (hI : Integrable (fun w => Y w-Z w) P) :
    (∫ w, Y w-Z w ∂P)=0 := by
  sorry
