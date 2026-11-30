-- Prove2me | Theorems.hex_a7.hex_c8.Thm_Kyprianou_Ch06_WorkerC_markedClockSampleCountThreshold
-- name    : Kyprianou.Ch06.WorkerC.markedClockSampleCountThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T16:01:37.199957+00:00
-- url     : https://prove2.me/theorems/a7c8fc07-7828-586d-aca3-fdd252753006
-- title:
--   Marked clock contact-count threshold from distinct countable clock samples
-- statement:
--   The number of positive locally finite contacts before T is at least k exactly when k+1 distinct values of the positive-mark clock can be sampled on any countable dense time family including T.
-- source:
--   Kyprianou (2006), Definition 6.1; adapted contact-count observability for Theorem 6.10.

import Mathlib
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
open Set Filter Function
open scoped NNReal Topology
set_option autoImplicit false

/-- The number of contacts is recovered from distinct sampled clock
values, without observing the numerical marks separately. -/

theorem Kyprianou.Ch06.WorkerC.markedClockSampleCountThreshold (C : Set NNReal) (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (M : Nat → NNReal) (hM : ∀ i, 0 < M i) (T : NNReal)
    (q : Nat → NNReal) (hq : ∀ j, q j ≤ T) (hq0 : q 0 = T)
    (hdense : ∀ a b : NNReal, a < b → b ≤ T →
      ∃ j : Nat, a < q j ∧ q j < b)
    (k : Nat) :
    let N := fun t : NNReal => (C ∩ Ioc 0 t).ncard
    let L := fun t : NNReal => ∑ i ∈ Finset.range (N t+1), M i
    k ≤ N T ↔ ∃ z : Fin (k+1) → Nat, Injective (fun i => L (q (z i))) := by
  sorry
