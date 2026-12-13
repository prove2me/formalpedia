-- Prove2me | Theorems.hex_bb.hex_c1.Thm_MindUpload_TraceArea_exactWeightedTraceArea
-- name    : MindUpload.TraceArea.exactWeightedTraceArea
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T00:34:49.316265+00:00
-- url     : https://prove2.me/theorems/bbc146de-d5f9-5216-8b55-fe3331aaead9
-- title:
--   Exact weighted-total range for a rate-limited trace from endpoint checkpoints
-- statement:
--   ENGRAM uses fictional early and delayed measurements to ask what the observed delays actually justify. Consider a synthetic extension with an unbounded real-valued comparison score, not a probability. Suppose the benchmark retained just two exact checkpoints $a=f(0)$ and $b=f(T)$ for a real-valued trace, with $T\ge0$. Assume the trace has rate limit $k\ge0$: for all $x\le y$, $|f(y)-f(x)|\le k(y-x)$. The checkpoints are compatible, $|b-a|\le kT$. We want to audit a weighted total at a finite set of sampling times $t_i\in[0,T]$ with known nonnegative weights $w_i$.
--
--   Prove that a total $z$ is attained by some single trace satisfying the checkpoint and rate constraints if and only if
--   $$
--   \sum_i w_i\max(a-kt_i,b-k(T-t_i))
--   \;\le z\le\;
--   \sum_i w_i\min(a+kt_i,b+k(T-t_i)).
--   $$
--   The criterion must be exact for the aggregate: it is not enough to bound each sample separately without showing that the proposed total can come from one common trace. It applies to summaries of exact real-valued traces under the specified rate limit, not to checking whether actual neural recordings obey that limit or to estimating uncertainty in the checkpoints.
-- source:
--   https://mind-upload.com/projects/engram/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MindUpload.TraceArea

def RateBound (k : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, x ≤ y → f x - k*(y-x) ≤ f y ∧ f y ≤ f x + k*(y-x)

theorem exactWeightedTraceArea
    {I : Type*} [Fintype I] (time w : I → ℝ) (T k a b z : ℝ)
    (hT : 0 ≤ T) (hk : 0 ≤ k) (hab : |b-a| ≤ k*T)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ time i ∧ time i ≤ T) :
    let L := ∑ i, w i * max (a-k*time i) (b-k*(T-time i))
    let U := ∑ i, w i * min (a+k*time i) (b+k*(T-time i))
    (∃ f : ℝ → ℝ, RateBound k f ∧ f 0 = a ∧ f T = b ∧
      (∑ i, w i * f (time i)) = z) ↔ L ≤ z ∧ z ≤ U := by sorry

end MindUpload.TraceArea
