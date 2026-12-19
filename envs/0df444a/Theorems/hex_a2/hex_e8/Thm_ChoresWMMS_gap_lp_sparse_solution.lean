-- Prove2me | Theorems.hex_a2.hex_e8.Thm_ChoresWMMS_gap_lp_sparse_solution
-- name    : ChoresWMMS.gap_lp_sparse_solution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:44:22.660836+00:00
-- url     : https://prove2.me/theorems/a2e86c1d-7a7f-5129-9e83-a1a2221543a9
-- title:
--   A feasible assignment LP has a solution splitting at most $n$ items
-- statement:
--   A feasible assignment LP has a solution splitting at most $n$ items.
--
--   Let $n$ agents and $m$ items be given, with costs $v_i(e_j)\in\mathbb R$, budgets $T_i$ and an eligibility relation $\mathcal E\subseteq[n]\times[m]$. Suppose the LP
--   $$
--   x_{ij}\ge0,\qquad x_{ij}=0\ \ ((i,j)\notin\mathcal E),\qquad \sum_i x_{ij}=1\ \ (j\in[m]),\qquad \sum_j v_i(e_j)x_{ij}\le T_i\ \ (i\in[n])
--   $$
--   is feasible. Then it has a feasible solution $x$ in which at most $n$ items are fractionally split:
--   $$
--   \bigl|\{\,j:\ x_{ij}\neq0\text{ for at least two agents } i\,\}\bigr|\le n .
--   $$
--
--   The feasible region is a nonempty compact polytope, so it has an extreme point (a basic feasible solution). Such a point has at most $n+m$ nonzero entries, and every item uses at least one. This is the structural fact behind rounding the fractional $\alpha$-WMMS allocation in the source (Appendix A.2): all but at most $n$ items are already assigned integrally.
-- source:
--   arXiv:2510.06581v2, Appendix A.2 Proof of Theorem 2, p. 29: 'we can find a basic feasible solution to this program and get an α-WMMS fractional allocation ... apply standard rounding techniques [29]'; vertex sparsity as in Lenstra–Shmoys–Tardos (1990), Lemma 1 / Shmoys–Tardos (1993).

import Mathlib

namespace ChoresWMMS

theorem gap_lp_sparse_solution {n m : ℕ} (v : Fin n → Fin m → ℝ) (T : Fin n → ℝ) (elig : Fin n → Fin m → Prop)
    (hne : ∃ y : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ y i j) ∧ (∀ i j, ¬ elig i j → y i j = 0) ∧
        (∀ j, ∑ i, y i j = 1) ∧ (∀ i, ∑ j, v i j * y i j ≤ T i)) :
    ∃ x : Fin n → Fin m → ℝ, ((∀ i j, 0 ≤ x i j) ∧ (∀ i j, ¬ elig i j → x i j = 0) ∧
        (∀ j, ∑ i, x i j = 1) ∧ (∀ i, ∑ j, v i j * x i j ≤ T i)) ∧
      (Finset.univ.filter (fun j => 2 ≤ (Finset.univ.filter (fun i => x i j ≠ 0)).card)).card ≤ n := by sorry

end ChoresWMMS
