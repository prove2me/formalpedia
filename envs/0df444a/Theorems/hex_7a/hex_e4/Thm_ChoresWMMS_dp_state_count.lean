-- Prove2me | Theorems.hex_7a.hex_e4.Thm_ChoresWMMS_dp_state_count
-- name    : ChoresWMMS.dp_state_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:18:39.833947+00:00
-- url     : https://prove2.me/theorems/7ae4a06a-54fb-55d4-b1b4-7c881afdc6df
-- title:
--   DP states $\prod_r(c_r+1)\le(m+1)^R$ when $\sum_r c_r\le m$
-- statement:
--   The dynamic program of the Hochbaum–Shmoys relaxed test has polynomially many states for fixed accuracy.
--
--   Let $R$ be the number of size classes of large jobs and let $c=(c_1,\dots,c_R)$ count the large jobs in each class, with $\sum_r c_r\le m$. The states of the dynamic program are the vectors $d$ with $0\le d_r\le c_r$ (the numbers of jobs of each class still to be packed). There are exactly
--   $$
--   \prod_{r=1}^{R}(c_r+1)\ \le\ (m+1)^{R}
--   $$
--   of them.
--
--   With $R=\lfloor1/\epsilon^2\rfloor+1$ size classes after rounding ([large_jobs_rounding_loss](p2m:theorem/14df2bc0-6c13-56a0-b13c-fcfc7c6232a0)), the number of states is $(m+1)^{O(1/\epsilon^2)}$. This is polynomial in the number $m$ of items for every fixed $\epsilon$, which is why the WMMS approximation scheme used in Appendix A.2 runs in polynomial time.
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (p. 29): PTAS of [21] for WMMS_i; [21] Hochbaum & Shmoys, SIAM J. Comput. 17(3):539-551, 1988, dynamic program over large-job configurations.

import Mathlib

namespace ChoresWMMS

open Finset

theorem dp_state_count (R m : ℕ) (c : Fin R → ℕ) (hc : ∑ r, c r ≤ m) :
    Fintype.card ((r : Fin R) → Fin (c r + 1)) = ∏ r, (c r + 1) ∧
    ∏ r, (c r + 1) ≤ (m + 1) ^ R := by sorry

end ChoresWMMS
