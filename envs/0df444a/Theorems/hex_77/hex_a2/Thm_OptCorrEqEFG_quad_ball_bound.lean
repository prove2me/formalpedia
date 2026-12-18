-- Prove2me | Theorems.hex_77.hex_a2.Thm_OptCorrEqEFG_quad_ball_bound
-- name    : OptCorrEqEFG.quad_ball_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:54:12.686985+00:00
-- url     : https://prove2.me/theorems/77a257b2-0a1e-59c7-84c2-f3e8d146bdd2
-- title:
--   Ball bound for quadratic real systems
-- statement:
--   This is the classical bound on the size of a solution of a system of real polynomial equations (Vorobjov; Grigor'ev–Vorobjov; in explicit form Basu–Roy), specialised to quadratic equations with small integer coefficients.
--
--   For a vector $x=(x_1,\dots,x_N)\in\mathbb R^N$ write $\hat x=(1,x_1,\dots,x_N)\in\mathbb R^{N+1}$, with coordinates indexed by $0,1,\dots,N$. A system of $k$ quadratic equations in $N$ real unknowns is given by integer matrices $A_1,\dots,A_k\in\mathbb Z^{(N+1)\times(N+1)}$; the $t$-th equation is
--   $$
--   f_t(x)=\hat x^{\top}A_t\,\hat x=\sum_{i=0}^{N}\sum_{j=0}^{N}(A_t)_{ij}\,\hat x_i\hat x_j=0 .
--   $$
--   **Theorem.** There is an absolute constant $c\in\mathbb N$ with the following property. Let $N,k\ge 0$ and let $A_1,\dots,A_k$ be integer matrices with all entries satisfying $|(A_t)_{ij}|\le 2$. If the system $f_1(x)=\dots=f_k(x)=0$ has a real solution, then it has a real solution $x$ with
--   $$
--   |x_i|\le 2^{2^{c(N+1)}}\qquad\text{for every } i=1,\dots,N .
--   $$
--   Thus every nonempty real algebraic set defined by quadratic equations with coefficients of bounded bit length meets a ball of radius doubly exponential in the number of variables, independently of the number of equations.
--
--   This is the quantitative input that makes the existential theory of the reals hard already for feasibility problems over compact domains such as simplices: once a solution is known to exist inside a box of radius $2^{2^{c(N+1)}}$, the unknowns can be rescaled into a simplex using a polynomial-size repeated-squaring chain.
--
--   **Formalization Note** The vector $\hat x$ is `Matrix.vecCons 1 x`. The bound holds for the sup norm, which is implied by the Euclidean-norm bound of the sources. Since the coefficients have absolute value at most $2$, there are at most $5^{(N+1)^2}$ distinct equations, so the bound need not depend on $k$.
-- source:
--   Basu and Roy, Bounding the radii of balls meeting every connected component of semi-algebraic sets, J. Symbolic Comput. 45 (2010), Theorem 4; as quoted in Schaefer and Štefankovič, Fixed points, Nash equilibria, and the existential theory of the reals, Theory Comput. Syst. 60 (2017), Theorem 3.1 and Corollary 3.1 (pp. 6-7); Grigor'ev and Vorobjov (1988)

import Mathlib

theorem OptCorrEqEFG.quad_ball_bound : ∃ c : ℕ, ∀ (N k : ℕ) (A : Fin k → Fin (N + 1) → Fin (N + 1) → ℤ),
    (∀ t i j, |A t i j| ≤ 2) →
    (∃ x : Fin N → ℝ, ∀ t, ∑ i, ∑ j, (A t i j : ℝ) * Matrix.vecCons 1 x i * Matrix.vecCons 1 x j = 0) →
    ∃ x : Fin N → ℝ, (∀ t, ∑ i, ∑ j, (A t i j : ℝ) * Matrix.vecCons 1 x i * Matrix.vecCons 1 x j = 0) ∧
      ∀ i, |x i| ≤ (2 : ℝ) ^ 2 ^ (c * (N + 1)) := by sorry
