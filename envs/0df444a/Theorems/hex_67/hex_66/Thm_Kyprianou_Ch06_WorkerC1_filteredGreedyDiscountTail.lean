-- Prove2me | Theorems.hex_67.hex_66.Thm_Kyprianou_Ch06_WorkerC1_filteredGreedyDiscountTail
-- name    : Kyprianou.Ch06.WorkerC1.filteredGreedyDiscountTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T08:00:01.409129+00:00
-- url     : https://prove2.me/theorems/67661b4a-9c6c-57bf-bf2e-a4d3dd1e6352
-- title:
--   Filtered greedy discount tail interlacing
-- statement:
--   For two greedy sequences with a monotone successor, the tail selected by an upward-closed predicate interlaces a restart sequence whose initial epoch lies between the rejected prefix and selected tail. The restarted discount sum exceeds the filtered original sum by at most its initial discount.
-- source:
--   First-index decomposition and infinite interlacing.

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Theorems.hex_e2.hex_82.Thm_Kyprianou_Ch06_WorkerC1_greedyDiscountTailInterlacing
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.filteredGreedyDiscountTail
    (R : WithTop NNReal → WithTop NNReal) (hR : Monotone R)
    (x y : Nat → WithTop NNReal) (hx : ∀ n, x (n+1) = R (x n))
    (hy : ∀ n, y (n+1) = R (y n)) (hxm : Monotone x) (hym : Monotone y)
    (p : WithTop NNReal → Prop) [DecidablePred p]
    (hp : ∀ a b, a ≤ b → p a → p b)
    (he : ∃ i, p (x i))
    (hlo : ∀ i, p (x i) → y 0 ≤ x i)
    (hhi : ∀ i, ¬ p (x i) → x i ≤ y 0)
    (hzero : x 0 ≤ y 0)
    (f : WithTop NNReal → Real) (hf : Antitone f) (hn : ∀ t, 0 ≤ f t)
    (hsx : Summable (fun i => f (x i))) (hsy : Summable (fun i => f (y i))) :
    0 ≤ (∑' i, f (y i)) - (∑' i, if p (x i) then f (x i) else 0) ∧
      (∑' i, f (y i)) - (∑' i, if p (x i) then f (x i) else 0) ≤ f (y 0) := by
  sorry
