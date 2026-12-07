-- Prove2me | Theorems.hex_a0.hex_97.Thm_MindUpload_PairedMargins_exactPairedSignPBounds
-- name    : MindUpload.PairedMargins.exactPairedSignPBounds
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-06T12:52:36.514696+00:00
-- url     : https://prove2.me/theorems/a0973421-425e-5a1b-bb1e-b46cf54d0065
-- title:
--   Sharp bounds on a paired sign-test p-value when only the success margins survive
-- statement:
--   OpenRI recomputes exact sign tests from reported counts and seeks to make statistical reporting errors traceable. Consider a complementary audit: two procedures were scored on the same $N$ items, and the report preserves only their success counts $a<b\le N$, not the item-level pairing. For a candidate table with these margins, let $k$ count items where the first procedure alone succeeds. The second alone then succeeds on $k+b-a$ items.
--
--   Assume the exact conditional paired sign test against the first procedure uses independent fair signs on the discordant items under the null. For the one-sided alternative favoring the second procedure, the inclusive tail (counting first-only successes) is
--   $$
--   p(k)=2^{-(2k+b-a)}\sum_{j=0}^{k}\binom{2k+b-a}{j}.
--   $$
--   Prove that $p(k)$ is nondecreasing in $k$, and that the compatible values of $k$ are exactly the integers $0\le k\le K=\min(a,N-b)$. Conclude that the minimum and maximum compatible p-values are $p(0)$ and $p(K)$, and that each endpoint is attained by a table. No claim is made that every real value between the endpoints can occur. For example, at $N=40,\ a=15,\ b=20$, the smallest compatible p-value is $1/32$ while the largest exceeds $0.05$.
--
--   This is a synthetic audit question about the information absent from the report, not a claim about any manuscript. It does not address approximate tests, rounded success counts, or dependence between items.
-- source:
--   https://mind-upload.com/projects/openri/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped BigOperators

namespace MindUpload.PairedMargins

theorem exactPairedSignPBounds (N a b : ℕ) (hab : a < b) (hb : b ≤ N) :
    let p : ℕ → ℚ := fun k =>
      (∑ j ∈ Finset.range (k+1), ((2*k+(b-a)).choose j : ℚ)) / 2^(2*k+(b-a))
    let feasible : ℕ → Prop := fun k => ∃ w y z : ℕ,
      w+k=a ∧ w+y=b ∧ w+k+y+z=N
    let K := min a (N-b)
    Monotone p ∧ feasible 0 ∧ feasible K ∧
    (∀ k, feasible k ↔ k ≤ K) ∧
    (∀ k, feasible k → p 0 ≤ p k ∧ p k ≤ p K) := by sorry

end MindUpload.PairedMargins
