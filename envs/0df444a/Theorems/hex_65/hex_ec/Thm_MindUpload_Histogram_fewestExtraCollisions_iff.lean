-- Prove2me | Theorems.hex_65.hex_ec.Thm_MindUpload_Histogram_fewestExtraCollisions_iff
-- name    : MindUpload.Histogram.fewestExtraCollisions_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-04T11:45:45.166839+00:00
-- url     : https://prove2.me/theorems/65ecb983-c7b4-5cf8-9fcc-7d6928071a3c
-- title:
--   Sharp lower bound on equal-output pairs after completing a sharded histogram
-- statement:
--   A distributed model enumeration groups models by their output signatures. The accepted shards contribute initial counts $a_i$ in each of finitely many signature bins. Exactly $M$ additional models remain unreported, but their signatures are unknown. A completion adds nonnegative integer counts $x_i$ with total $M$. Let $n_i=a_i+x_i$ and $m=\min_i n_i$. The number of unordered pairs with equal signatures is
--   $$C(x)=\sum_i \frac{n_i(n_i-1)}{2}.$$
--   Prove that a completion minimizes $C(x)$ among all completions with the same total if and only if $x_i>0$ implies $n_i\le m+1$ for every bin $i$. This criterion can certify the sharp lower collision count when some shard results are missing. It does not impute missing signatures or estimate biological identifiability.
--   Formalization note: the bins are nonempty as a family; a bin attaining $m$ is supplied, and twice the collision count is used to avoid division.
-- source:
--   https://mind-upload.com/projects/distributed/

import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace MindUpload.Histogram

theorem fewestExtraCollisions_iff
    {I : Type*} [Fintype I] [DecidableEq I]
    (a x : I → ℤ) (hx : ∀ i, 0 ≤ x i) (j₀ : I)
    (hmin : ∀ j, a j₀ + x j₀ ≤ a j + x j) :
    (∀ y : I → ℤ, (∀ i, 0 ≤ y i) → (∑ i, y i) = (∑ i, x i) →
       (∑ i, (a i + x i) * (a i + x i - 1)) ≤
       (∑ i, (a i + y i) * (a i + y i - 1))) ↔
    (∀ i, 0 < x i → a i + x i ≤ a j₀ + x j₀ + 1) := by sorry
end MindUpload.Histogram
