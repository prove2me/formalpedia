-- Prove2me | Theorems.hex_9a.hex_6e.Thm_collatz_nonmerging_scaled_syracuse_prefix_drift_count
-- name    : collatz_nonmerging_scaled_syracuse_prefix_drift_count
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T19:06:32.334422+00:00
-- url     : https://prove2.me/theorems/9a6e7645-b184-57ea-80b4-376c86e983aa
-- title:
--   A scaled valuation-prefix count for distinct Syracuse orbits with no smaller merger
-- statement:
--   Let $n\ge 7$ be odd, and suppose the ordinary Collatz orbit of $n$ does not meet the orbit of any smaller positive integer. Set $y=T^{s+1}(n)$ for a natural number $s$. Suppose the first $L$ Syracuse orbit points from $y$ are distinct, where $L\ge 1$.
--
--   For each $k<L$, let $K_k$ be the sum of the first $k$ two-adic valuations of $3T^i(y)+1$. For an integer $q\ge 1$, let $E$ count the indices $k<L$ with $3^k\le q2^{K_k}$. Then
--   $$
--   (n-4+3E)^9(n-6)\le(qy)^9\bigl(n-6+6\lceil L/2\rceil\bigr).
--   $$
--   The threshold $q$ allows the bound to count prefixes across a range of coefficient growth rates.
-- source:
--   Refines the proved Collatz mission prefix-count bound and adapts its product estimate, https://prove2.me/theorems/1aaac8d6-7481-5ab9-b45a-36f082dd7304. Uses the exact valuation budget at https://prove2.me/theorems/e43c05da-e39f-4490-9e1d-149fb3e6a999.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem collatz_nonmerging_scaled_syracuse_prefix_drift_count (n s L q : ℕ) (hq : 0 < q) (hn : 7 ≤ n) (hodd : ¬ Even n)
    (hno : ¬ ∃ k a b : ℕ, 0 < k ∧ k < n ∧ collatzStep^[a] n = collatzStep^[b] k)
    (hL : 0 < L)
    (hinj : let y := syracuseStep^[s+1] n
      Set.InjOn (fun i : ℕ => syracuseStep^[i] y) {i | i < L}) :
    let y := syracuseStep^[s+1] n
    let count := ((Finset.range L).filter fun k =>
      3^k ≤ q * 2^((Finset.range k).sum fun i => (3*syracuseStep^[i] y+1).factorization 2)).card
    (n-4+3*count)^9*(n-6) ≤ (q*y)^9*(n-6+6*((L+1)/2)) := by sorry
