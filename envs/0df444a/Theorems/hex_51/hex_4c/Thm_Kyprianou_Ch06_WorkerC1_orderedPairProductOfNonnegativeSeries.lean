-- Prove2me | Theorems.hex_51.hex_4c.Thm_Kyprianou_Ch06_WorkerC1_orderedPairProductOfNonnegativeSeries
-- name    : Kyprianou.Ch06.WorkerC1.orderedPairProductOfNonnegativeSeries
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T08:15:09.268052+00:00
-- url     : https://prove2.me/theorems/514c95de-98ab-5a08-a1fe-747fd97a6c71
-- title:
--   Ordered-pair decomposition of a product of nonnegative series
-- statement:
--   The product of two summable nonnegative series decomposes into their weakly and strictly ordered pair contributions for any assigned linearly ordered times.
-- source:
--   Absolutely summable double-series partition.

import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.orderedPairProductOfNonnegativeSeries
    {I J L : Type} [LinearOrder L]
    (x : I → L) (y : J → L) (a : I → Real) (b : J → Real)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hsa : Summable a) (hsb : Summable b) :
    (∑' i, a i) * (∑' j, b j) =
      (∑' i, a i * ∑' j, if x i ≤ y j then b j else 0) +
      (∑' j, b j * ∑' i, if y j < x i then a i else 0) := by
  sorry
