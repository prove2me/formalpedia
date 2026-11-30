-- Prove2me | Theorems.hex_9d.hex_5b.Thm_Kyprianou_Ch07_Bridges_zeroMeanStationaryWalkCannotDriftDown
-- name    : Kyprianou.Ch07.Bridges.zeroMeanStationaryWalkCannotDriftDown
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:34:48.3777+00:00
-- url     : https://prove2.me/theorems/9d5bd02a-4e0c-4921-87ac-c358e074e137
-- title:
--   Zero-mean integrable stationary-increment walk cannot drift down
-- statement:
--   Under negative drift the future increment suprema are finite almost surely and have stationary marginal laws. The reflected recursion bounds the difference of consecutive suprema by the absolute increment and makes this difference at least the increment. Identical distribution and integrability of the difference imply that its mean is zero; since the increment has zero mean, their difference is nonnegative with zero integral and hence vanishes almost surely. Telescoping shows that the future supremum plus the walk value is constant across all indices. Negative drift would then force the stationary finite suprema to diverge to positive infinity, a contradiction.
-- source:
--   Kyprianou (2006), Theorem 7.2(iii); stationary future supremum argument.

import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.zeroMeanStationaryWalkCannotDriftDown {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hm : ∀ n, Measurable (S n))
    (hShift : ∀ n, P.map (fun (w : Omega) (k : Nat) => S (n+k) w-S n w) =
      P.map (fun (w : Omega) (k : Nat) => S k w))
    (hi : ∀ n, Integrable (fun w => S (n+1) w-S n w) P)
    (hz : ∀ n, (∫ w, S (n+1) w-S n w ∂P)=0) :
    ¬ (∀ᵐ w ∂P, Tendsto (fun n : Nat => S n w) atTop atBot) := by
  sorry
