-- Prove2me | Theorems.hex_c7.hex_26.Thm_ChoresWMMS_gap_vertex_support_bound
-- name    : ChoresWMMS.gap_vertex_support_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:41:34.663103+00:00
-- url     : https://prove2.me/theorems/c7260997-abc6-5c6e-a8ef-980527dc847f
-- title:
--   Basic feasible solutions of the assignment LP have at most $n+m$ nonzeros
-- statement:
--   A basic feasible solution of the assignment LP has at most $n+m$ nonzero entries.
--
--   Let $n$ agents and $m$ items be given, with costs $v_i(e_j)\in\mathbb R$, budgets $T_i$, and an eligibility relation $\mathcal E\subseteq[n]\times[m]$ (in the source, $(i,j)$ is eligible when $v_i(e_j)\le\mathrm{WMMS}_i$). Consider the polytope $P$ of fractional assignments $x=(x_{ij})$ with
--
--   1. $x_{ij}\ge0$ for all $i,j$, and $x_{ij}=0$ whenever $(i,j)\notin\mathcal E$;
--   2. $\sum_{i}x_{ij}=1$ for every item $j$;
--   3. $\sum_{j}v_i(e_j)\,x_{ij}\le T_i$ for every agent $i$.
--
--   If $x$ is an extreme point of $P$ (a basic feasible solution), then
--   $$
--   \bigl|\{(i,j): x_{ij}\neq0\}\bigr|\le n+m .
--   $$
--
--   This is the sparsity property of basic feasible solutions that the generalized-assignment rounding of [29] relies on. A vertex has at most $n+m$ positive variables, so at most $n$ items are split fractionally. The source invokes it by "finding a basic feasible solution" of the LP before rounding.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.2 Proof of Theorem 2, p. 29: 'we can find a basic feasible solution to this program ... this linear program is in the form of a generalized assignment problem; hence, we can apply standard rounding techniques [29]' ([29] Shmoys–Tardos 1993; sparsity of vertices as in Lenstra–Shmoys–Tardos 1990, Lemma 1).

import Mathlib

namespace ChoresWMMS

theorem gap_vertex_support_bound {n m : ℕ} (v : Fin n → Fin m → ℝ) (T : Fin n → ℝ) (elig : Fin n → Fin m → Prop)
    (x : Fin n → Fin m → ℝ)
    (hx : x ∈ Set.extremePoints ℝ
      {y : Fin n → Fin m → ℝ | (∀ i j, 0 ≤ y i j) ∧ (∀ i j, ¬ elig i j → y i j = 0) ∧
        (∀ j, ∑ i, y i j = 1) ∧ (∀ i, ∑ j, v i j * y i j ≤ T i)}) :
    (Finset.univ.filter (fun p : Fin n × Fin m => x p.1 p.2 ≠ 0)).card ≤ n + m := by sorry

end ChoresWMMS
