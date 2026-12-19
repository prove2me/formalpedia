-- Prove2me | Theorems.hex_79.hex_c1.Thm_ChoresWMMS_gap_lp_rational_solution
-- name    : ChoresWMMS.gap_lp_rational_solution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:15:39.84382+00:00
-- url     : https://prove2.me/theorems/79c159b8-1765-545e-9e48-70f35b38e6aa
-- title:
--   The App. A.2 assignment LP has a rational solution whenever it is feasible
-- statement:
--   Rationality of the linear program in Appendix A.2 (the generalized-assignment LP behind Theorem 2).
--
--   Let $n,m\ge0$, let $v_i(e_j)\in\mathbb Q$ be rational costs and $T_i\in\mathbb Q$ rational thresholds ($i\in[n]$, $j\in[m]$). Consider the constraints
--   $$
--   \begin{aligned}
--   &x_{ij}\ge0,\qquad \sum_{i=1}^n x_{ij}=1\quad(j\in[m]),\\
--   &x_{ij}>0\ \Rightarrow\ v_i(e_j)\le T_i,\qquad \sum_{j=1}^m v_i(e_j)\,x_{ij}\le T_i\quad(i\in[n]).
--   \end{aligned}
--   $$
--   If these constraints have a real solution $x\in\mathbb R^{n\times m}$, they also have a rational solution $x\in\mathbb Q^{n\times m}$.
--
--   Appendix A.2 asserts that one can "find a basic feasible solution to this program" and round it. A Turing machine can only output rational numbers, so this rational feasible point is what the polynomial-time algorithm manipulates. The support condition $x_{ij}>0\Rightarrow v_i(e_j)\le T_i$ becomes the linear constraint $x_{ij}\le0$ for each forbidden pair, so the system is a rational polyhedron.
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (pp. 29-30): the linear programs with thresholds alpha*WMMS_i and alpha(1+eps/2alpha)WMMS_i; 'we can find a basic feasible solution to this program'.

import Mathlib

namespace ChoresWMMS

theorem gap_lp_rational_solution {n m : ℕ} (v : Fin n → Fin m → ℚ) (T : Fin n → ℚ)
    (hfeas : ∃ x : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
      (∀ i j, 0 < x i j → (v i j : ℝ) ≤ T i) ∧ (∀ i, ∑ j, (v i j : ℝ) * x i j ≤ T i)) :
    ∃ x : Fin n → Fin m → ℚ, (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
      (∀ i j, 0 < x i j → v i j ≤ T i) ∧ (∀ i, ∑ j, v i j * x i j ≤ T i) := by sorry

end ChoresWMMS
