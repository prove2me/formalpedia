-- Prove2me | Theorems.hex_89.hex_a1.Thm_ChoresWMMS_fractional_relaxation
-- name    : ChoresWMMS.fractional_relaxation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:12:48.457882+00:00
-- url     : https://prove2.me/theorems/89a102ae-09c7-5b36-8808-f8b01255098c
-- title:
--   Theorem 4 proof: integral allocations embed as fractional ones with equal costs; $0\le\beta_i\le1$
-- statement:
--   This records the two basic facts about fractional allocations used in the proof of Theorem 4 (Appendix C.1).
--
--   A fractional allocation assigns to every agent $a$ and item $e$ a fraction $0\le f(a,e)\le1$ with $\sum_{a\in N}f(a,e)=1$ for each $e$. Agent $a$'s cost under it is $\sum_{e\in M}v_a(e)f(a,e)$.
--
--   1. **Integral allocations are fractional.** For every instance $(N,M,w,v)$ and every allocation $A=(A_a)_{a\in N}$, setting $f(a,e)=1$ if $e\in A_a$ and $f(a,e)=0$ otherwise defines a fractional allocation $X$, and every agent's cost is unchanged:
--   $$\sum_{e\in M}v_a(e)f(a,e)=v_a(A_a)\qquad\text{for all }a\in N .$$
--   2. **The shares $\beta_i$ are fractions.** In the instance of Theorem 4 with $\Delta=2^k$, let $X$ be any fractional allocation and $1\le i\le k-1$. Then
--   $$\beta_i=\frac{\sum_{a\in G_i,\ e\in M^2_{i+1}}f(a,e)}{|M^2_{i+1}|}\quad\text{satisfies}\quad 0\le\beta_i\le1,$$
--   where $|M^2_{i+1}| = n_{i+1}=\Delta^{i}$.
--
--   Item 1 is the sentence "an integral allocation is a special case of a fractional allocation, and the transformation from $A$ to a fractional allocation $X$ itself has no impact on agents' costs". Item 2 is the range of the quantity $\beta_i$ ("the percentage of items in $M^2_{i+1}$ that are allocated to agents in $G_i$") used in Claim 13 and the final counting step.
--
--   **Formalization Note** Fractional allocations are `FractionalAllocation N M`, costs are `fracCost`, and $\beta_i$ is `betaShare k X i`, whose denominator is $\Delta^i$. The proof also shows that $M^2_{i+1}$ has exactly $\Delta^{i}$ items.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.1, p. 32: 'Denote by 0 <= f(a, e) <= 1 the fraction of item e allocated to agent a ... sum_a f(a, e) = 1 ... An integral allocation is a special case of a fractional allocation, and the transformation from A to a fractional allocation X itself has no impact on agents' costs'; pp. 32-33: definition of beta_i as the percentage of items in M^2_{i+1} allocated to agents in G_i

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem fractional_relaxation :
    (∀ {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] (I : Instance N M) (A : M → N),
      ∃ X : FractionalAllocation N M, (∀ a e, X.f a e = if A e = a then 1 else 0) ∧
        ∀ a, fracCost I X a = I.cost a (bundle A a)) ∧
    (∀ (k i : ℕ), 1 ≤ i → i + 1 ≤ k → ∀ X : FractionalAllocation (T4Agent k) (T4Item k),
      0 ≤ betaShare k X i ∧ betaShare k X i ≤ 1) := by sorry

end ChoresWMMS
