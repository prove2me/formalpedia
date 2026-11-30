-- Prove2me | Theorems.hex_be.hex_e5.Thm_ChenCapacityTerminals_Exact_Sched_budget_doubling
-- name    : ChenCapacityTerminals.Exact.Sched.budget_doubling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:46:38.533774+00:00
-- url     : https://prove2.me/theorems/bee558d8-6d34-46ee-a588-b34b4a7b0866
-- title:
--   Corollary 4.2: the rate test passes once $p\ge 2R$, and doubling budgets cost $(k+1)M+8nR$
-- statement:
--   This is the budget-doubling argument in the proof of Corollary 4.2 (an exact rooted algorithm whose cost adapts to the unknown ratio $R$).
--
--   Let $f$ be the entering-capacity function, $b\ge 0$ the vertex masses, $\lambda$ the rooted minimum cut and
--   $$R=\max_{X}\frac{\lambda\,b(X)}{f(X)},$$
--   so that $f(X)\ge\lambda b(X)/R$ for every nonroot set $X$. Consider a dyadic scale $L$ with $0<L\le\lambda$, and set $U=2L$.
--
--   1. **The test succeeds once the budget is large enough.** For every budget $p\ge 2R$, the graph is conditioned at rate $U/p$:
--   $$\frac{U}{p}\,b(X)\le f(X)\qquad\text{for all }X .$$
--   2. **The geometric budgets have the claimed total cost.** Suppose the budgets $p=1,2,4,\dots,2^k$ are tried, one budget costs $M+np$ with $n\ge 0$, and $R\ge1$. If the last budget is the first one reaching $2R$ (so $k=0$ or $2^{k-1}<2R$), then
--   $$\sum_{i=0}^{k}\bigl(M+n2^i\bigr)\le (k+1)M+8nR .$$
--
--   In the paper: "At a scale with $L\le\lambda<U$ we have $U\le 2\lambda$. The test therefore succeeds as soon as $p\ge 2R$, since $f(X)\ge\lambda b(X)/R$ for all $X$ … The cost at one budget is $\widetilde O(M+np)$; since $1\le R\le M$, the geometric budgets have the claimed total size."
--
--   **Formalization Note.** The family of nonroot sets is an arbitrary finite family `Xs`. The definition of $R$ enters only through the hypothesis $f(X)\ge\lambda b(X)/R$. The upper scale condition $\lambda<U$ is not needed.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, proof of Corollary 4.2: 'At a scale with L ≤ λ < U we have U ≤ 2λ. The test therefore succeeds as soon as p ≥ 2R, since f(X) ≥ λb(X)/R for all X ... The cost at one budget is Õ(M + np); since 1 ≤ R ≤ M, the geometric budgets have the claimed total size.'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Sched

open Finset in
theorem budget_doubling {V : Type} (Xs : Finset (Finset V)) (f : Finset V → ℝ) (b : V → ℝ)
    (hb : ∀ X ∈ Xs, 0 ≤ X.sum b) (L lam R : ℝ) (hL : 0 < L) (hLl : L ≤ lam)
    (hR : 0 < R) (hrat : ∀ X ∈ Xs, lam * X.sum b / R ≤ f X) :
    -- the conditioning test at rate U/p, U = 2L, succeeds once p ≥ 2R
    (∀ p : ℝ, 2 * R ≤ p → ∀ X ∈ Xs, (2 * L) / p * X.sum b ≤ f X) ∧
    -- the geometric budgets 1, 2, ..., 2^k cost at most (k+1) M + 8 n R when 2^(k-1) < 2R
    (∀ (M n : ℝ) (k : ℕ), 0 ≤ n → (k = 0 ∨ (2 : ℝ) ^ (k - 1) < 2 * R) → 1 ≤ R →
      (∑ i ∈ range (k + 1), (M + n * 2 ^ i)) ≤ (k + 1) * M + 8 * n * R) := by sorry

end ChenCapacityTerminals.Exact.Sched
