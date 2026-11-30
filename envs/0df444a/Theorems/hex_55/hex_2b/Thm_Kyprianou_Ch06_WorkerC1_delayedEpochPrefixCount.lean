-- Prove2me | Theorems.hex_55.hex_2b.Thm_Kyprianou_Ch06_WorkerC1_delayedEpochPrefixCount
-- name    : Kyprianou.Ch06.WorkerC1.delayedEpochPrefixCount
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:18:10.254145+00:00
-- url     : https://prove2.me/theorems/552bf087-ae0d-54e8-8fcf-46a39613809a
-- title:
--   Positive spacing makes delayed epoch counts finite prefixes
-- statement:
--   Any extended nonnegative epoch sequence whose successive values are separated by a fixed positive delay has finite prefixes below each finite horizon, and membership in that prefix is equivalent to its index being smaller than the cardinality.
-- source:
--   Regenerative contact mesh deterministic count properties.

import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.delayedEpochPrefixCount
    (x : Nat → WithTop NNReal) (d : NNReal) (hd : 0 < d)
    (hstep : ∀ i, x i + (d : WithTop NNReal) ≤ x (i+1)) :
    ∀ (t : NNReal) (i : Nat),
      x i ≤ (t : WithTop NNReal) ↔ i < {j : Nat | x j ≤ (t : WithTop NNReal)}.ncard := by
  sorry
