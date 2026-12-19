-- Prove2me | Theorems.hex_67.hex_70.Thm_ChoresWMMS_gap_lst_rounding
-- name    : ChoresWMMS.gap_lst_rounding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:50:06.405646+00:00
-- url     : https://prove2.me/theorems/6770ce3b-1a0d-5912-a840-8ea2555b33ad
-- title:
--   Rounding a basic feasible solution: integral loads $\le T_i+b_i$ (Lenstra–Shmoys–Tardos)
-- statement:
--   Generalized-assignment rounding through a basic feasible solution (Lenstra–Shmoys–Tardos).
--
--   Let $n$ agents and $m$ items be given, with nonnegative costs $v_i(e_j)\ge0$, budgets $T_i$ and an eligibility relation $\mathcal E$. Let $b_i\ge0$ bound the cost of every eligible item for agent $i$: $(i,j)\in\mathcal E\implies v_i(e_j)\le b_i$. Suppose the LP
--   $$
--   x_{ij}\ge0,\qquad x_{ij}=0\ \ ((i,j)\notin\mathcal E),\qquad \sum_i x_{ij}=1,\qquad \sum_j v_i(e_j)x_{ij}\le T_i
--   $$
--   is feasible. Then there is an integral assignment $\sigma:[m]\to[n]$ using only eligible pairs such that, for every agent $i$,
--   $$
--   \sum_{j:\ \sigma(j)=i} v_i(e_j)\le T_i+b_i .
--   $$
--
--   In the source this is the "standard rounding technique [29]" applied to a basic feasible solution of the $\alpha$-WMMS LP. With $T_i=\alpha\,\mathrm{WMMS}_i$ and $b_i=\mathrm{WMMS}_i$ it gives a $(\alpha+1)\le 2\alpha$-WMMS allocation. Integrally assigned items keep their LP cost. Split items are matched to distinct agents of their support, so each agent receives at most one extra item.
-- source:
--   arXiv:2510.06581v2, Appendix A.2 Proof of Theorem 2, p. 29: 'find a basic feasible solution ... this linear program is in the form of a generalized assignment problem; hence, we can apply standard rounding techniques [29] to find a 2α-WMMS allocation'; rounding of vertex solutions via the pseudoforest matching as in Lenstra–Shmoys–Tardos (1990), Theorem 1.

import Mathlib

namespace ChoresWMMS

theorem gap_lst_rounding {n m : ℕ} (v : Fin n → Fin m → ℝ) (T b : Fin n → ℝ) (elig : Fin n → Fin m → Prop)
    (hv : ∀ i j, 0 ≤ v i j) (hb0 : ∀ i, 0 ≤ b i) (hb : ∀ i j, elig i j → v i j ≤ b i)
    (hne : ∃ y : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ y i j) ∧ (∀ i j, ¬ elig i j → y i j = 0) ∧
        (∀ j, ∑ i, y i j = 1) ∧ (∀ i, ∑ j, v i j * y i j ≤ T i)) :
    ∃ σ : Fin m → Fin n, (∀ j, elig (σ j) j) ∧
      ∀ i, ∑ j ∈ Finset.univ.filter (fun j => σ j = i), v i j ≤ T i + b i := by sorry

end ChoresWMMS
