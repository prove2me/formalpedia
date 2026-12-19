-- Prove2me | Theorems.hex_d6.hex_63.Thm_ChoresWMMS_lp_solution_fractional
-- name    : ChoresWMMS.lp_solution_fractional
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:19:50.359608+00:00
-- url     : https://prove2.me/theorems/d6635f5d-989e-57b5-a823-4b175430e37d
-- title:
--   A feasible WMMS-LP solution is a valid fractional $\alpha$-WMMS allocation
-- statement:
--   This is the remark after the linear program in the proof of Theorem 2 (Appendix A.2, p. 29): "A feasible solution of the above linear program can be viewed as a fractional $\alpha$-WMMS allocation, where $x_{ij}$ is the fraction of item $e_j$ assigned to agent $i$. Note that this allocation is valid since each item is fully allocated, and each agent can only get a non-negative fraction of an item."
--
--   Let $(N,M,w,v)$ be an instance with positive weights and nonnegative costs, let $T_i$ be a target value per agent, and let $\alpha$ be real. The paper takes $T_i=\mathrm{WMMS}_i$, and in the corrected program $T_i=(1+\frac{\epsilon}{2\alpha})\mathrm{WMMS}_i$. Let $x=(x_{ij})$ be a feasible solution of the generalized-assignment program
--
--   $$
--   \sum_{e_j\in M}v_i(e_j)\,x_{ij}\le\alpha\,T_i\quad(\forall i),\qquad
--   \sum_{i:\,v_i(e_j)\le T_i}x_{ij}=1\quad(\forall j),\qquad x_{ij}\ge0 .
--   $$
--
--   Then there is a fractional allocation $X=(f(i,e_j))$, with $0\le f\le1$ and $\sum_i f(i,e_j)=1$ for every item, such that:
--
--   1. $X$ only uses eligible pairs: $f(i,e_j)\ne0$ implies $v_i(e_j)\le T_i$;
--   2. $X$ agrees with $x$ on eligible pairs;
--   3. every agent's cost is within the target: $\sum_j v_i(e_j)f(i,e_j)\le\alpha\,T_i$.
--
--   The construction discards the entries of $x$ on ineligible pairs, which the program does not constrain. This justifies treating a feasible LP solution as a fractional allocation before rounding.
--
--   **Formalization Note** `FractionalAllocation` and `fracCost` are the platform definitions of a fractional allocation and of an agent's cost under it. The bound $f\le1$ is not assumed: it follows from the covering equality and nonnegativity.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.2, proof of Theorem 2, p. 29: 'A feasible solution of the above linear program can be viewed as a fractional α-WMMS allocation, where x_ij is the fraction of item e_j assigned to agent i. Note that this allocation is valid since each item is fully allocated, and each agent can only get a non-negative fraction of an item.'

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem lp_solution_fractional {N M : Type} [Fintype N] [DecidableEq N] [Fintype M]
    (I : Instance N M) (hV : I.Valid) (T : N → ℝ) (α : ℝ) (x : N → M → ℝ)
    (hx0 : ∀ i j, 0 ≤ x i j) (hcap : ∀ i, ∑ j, I.v i j * x i j ≤ α * T i)
    (hcov : ∀ j, ∑ i ∈ univ.filter (fun i => I.v i j ≤ T i), x i j = 1) :
    ∃ X : FractionalAllocation N M,
      (∀ i j, X.f i j ≠ 0 → I.v i j ≤ T i) ∧
      (∀ i j, I.v i j ≤ T i → X.f i j = x i j) ∧
      ∀ i, fracCost I X i ≤ α * T i := by sorry

end ChoresWMMS
