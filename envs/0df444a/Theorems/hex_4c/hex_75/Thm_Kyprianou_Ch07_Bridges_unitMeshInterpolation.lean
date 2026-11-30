-- Prove2me | Theorems.hex_4c.hex_75.Thm_Kyprianou_Ch07_Bridges_unitMeshInterpolation
-- name    : Kyprianou.Ch07.Bridges.unitMeshInterpolation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:02:13.863784+00:00
-- url     : https://prove2.me/theorems/4c752a63-6b81-525b-98d2-552ce667516c
-- title:
--   Deterministic finite-mean and infinite-mean unit-mesh interpolation
-- statement:
--   Use the natural floor n of time t. The ratio n/t tends to one by the floor bounds. The residual increment divided by t is bounded in absolute value by (M(n)/n)(n/t), which tends to zero. This gives the finite-limit interpolation by addition, and divergence to positive infinity when the integer-skeleton ratios diverge.
-- source:
--   Kyprianou (2006), Exercise 7.2, continuous-time interpolation.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.ConditionalProbability
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.unitMeshInterpolation (f : NNReal → Real) (M : Nat → Real)
    (hM : Tendsto (fun n : Nat => M n / (n : Real)) atTop (nhds 0))
    (hB : ∀ (n : Nat) (t : NNReal), (n : NNReal) ≤ t →
      t ≤ (n + 1 : NNReal) → |f t - f n| ≤ M n) :
    (∀ a : Real, Tendsto (fun n : Nat => f n / (n : Real)) atTop (nhds a) →
      Tendsto (fun t : NNReal => f t / (t : Real)) atTop (nhds a)) ∧
    (Tendsto (fun n : Nat => f n / (n : Real)) atTop atTop →
      Tendsto (fun t : NNReal => f t / (t : Real)) atTop atTop) := by
  sorry
