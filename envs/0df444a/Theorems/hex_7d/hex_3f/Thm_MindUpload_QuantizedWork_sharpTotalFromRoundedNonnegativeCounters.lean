-- Prove2me | Theorems.hex_7d.hex_3f.Thm_MindUpload_QuantizedWork_sharpTotalFromRoundedNonnegativeCounters
-- name    : MindUpload.QuantizedWork.sharpTotalFromRoundedNonnegativeCounters
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T16:32:08.013594+00:00
-- url     : https://prove2.me/theorems/7d3f05d8-d1c6-5fd9-92c5-b71bd7a4ec31
-- title:
--   Sharp total-work bounds from individually rounded nonnegative counters
-- statement:
--   Two simulation implementations report workload in different ways: one retains a rounded count for every stage, while the other compares an unrounded total. Assume the exact stage counts $x_i$ are nonnegative integers. The recorder uses an odd quantum $m=2r+1$ with integer $r\ge0$, and reports $q_i$ as the nearest integer to $x_i/m$. Equivalently, for each stage $mq_i-r\le x_i\le mq_i+r$; odd $m$ avoids ties. Only the reported nonnegative integers $q_i$ and the quantum are known. There are no shared constraints on the exact stage counts.
--
--   Let $S=\sum_iq_i$, $n$ be the number of stages and $K=\#\{i:q_i>0\}$. Prove that the exact lower and upper bounds on the unrounded total are
--   $$mS-rK\ \le\ \sum_i x_i\ \le\ mS+rn,$$
--   and that both bounds are attainable for every admissible report. In particular, a stage reported as zero can increase the upper bound, but cannot decrease the lower bound. For $m=5$ and reports $(0,0,3)$, the total can be as small as $13$ or as large as $21$. The result audits whether an apparent difference between workload reports could be caused by the stated rounding convention. It does not establish agreement of underlying trajectories, cover floating-point arithmetic, or assume independence in a statistical sense.
-- source:
--   https://mind-upload.com/history.html

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic

open scoped BigOperators

namespace MindUpload.QuantizedWork

theorem sharpTotalFromRoundedNonnegativeCounters {n : ℕ} (q : Fin n → ℤ)
    (r : ℤ) (hr : 0 ≤ r) (hq : ∀ i, 0 ≤ q i) :
    let m := 2*r+1
    let good := fun x : Fin n → ℤ =>
      ∀ i, 0 ≤ x i ∧ m*q i-r ≤ x i ∧ x i ≤ m*q i+r
    let total := fun x : Fin n → ℤ => ∑ i, x i
    let S := ∑ i, q i
    let K := ((Finset.univ.filter (fun i => 0 < q i)).card : ℤ)
    let lower := m*S-r*K
    let upper := m*S+r*(n:ℤ)
    (∀ x, good x → lower ≤ total x ∧ total x ≤ upper) ∧
    (∃ x, good x ∧ total x = lower) ∧ (∃ x, good x ∧ total x = upper) := by sorry

end MindUpload.QuantizedWork
