-- Prove2me | Theorems.hex_d4.hex_87.Thm_StudentTeacher976_Adaptivity_good_pair_residual_recurrence
-- name    : StudentTeacher976.Adaptivity.good_pair_residual_recurrence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:35:07.016408+00:00
-- url     : https://prove2.me/theorems/d4873ca5-2d9c-52bb-9c5e-9da856355b02
-- title:
--   Good-pair residual-set recurrence
-- statement:
--   Let $U$ be a finite set of cardinality $N$, let $1\le k\le N$, and let $G(S,x)$ be a predicate. Suppose every $k$-element subset $V\subseteq U$ contains an element $x$ with $G(V\setminus\{x\},x)$.
--
--   There is a subset $S\subseteq U$ of size $k-1$ such that, upon removing only its good neighbours,
--
--   $$
--   C_S=\{x\in U\setminus S:G(S,x)\},\qquad U'=U\setminus C_S,
--   $$
--
--   the residual cardinality satisfies
--
--   $$
--   k|U'|\le (k-1)|U|+(k-1).
--   $$
--
--   Equivalently, $|U'|\le\lambda |U|+\lambda$, where $\lambda=(k-1)/k$. This is the exact one-step recurrence used in the advice construction in §3.1, p.20. It removes the good neighbours without also removing $S$, as in the source. The case $k=1$ is included. The iteration stops before this lemma is applied to a set of size less than $k$.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC 2027 submission #976 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p.20, recursive definition of U_i and the inequality N_(i+1) ≤ λ N_i + λ immediately after the good-pair averaging display.

import Theorems.hex_b4.hex_32.Thm_StudentTeacher976_Adaptivity_good_pair_degree_bound
import Mathlib.Tactic.Linarith
set_option autoImplicit false
open scoped Classical
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.good_pair_residual_recurrence {α : Type*} [DecidableEq α] (U : Finset α)
    (k : ℕ) (hk : 0 < k) (hku : k ≤ U.card)
    (G : Finset α → α → Prop)
    (hgood : ∀ V ⊆ U, V.card = k → ∃ x ∈ V, G (V.erase x) x) :
    ∃ S ⊆ U, S.card = k - 1 ∧
      k * (U \ (U.filter fun x => x ∉ S ∧ G S x)).card ≤
        (k - 1) * U.card + (k - 1) := by sorry
