-- Prove2me | Theorems.hex_d7.hex_c8.Thm_ChoresWMMS_large_jobs_per_machine
-- name    : ChoresWMMS.large_jobs_per_machine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:55:59.783508+00:00
-- url     : https://prove2.me/theorems/d7c81a16-be00-5fc0-b72d-cc582311c23f
-- title:
--   Fewer than $1/\epsilon$ jobs of size $>\epsilon C$ fit in capacity $C$
-- statement:
--   A machine holds fewer than $1/\epsilon$ large jobs (the large-jobs step of the Hochbaum–Shmoys PTAS).
--
--   Let $C>0$ be a machine capacity and $\epsilon>0$. Let $S$ be a finite set of jobs that are all large for this machine, $p_e>\epsilon C$ for every $e\in S$, and that fit on it, $\sum_{e\in S}p_e\le C$. Then
--   $$
--   |S|\cdot\epsilon<1,\qquad\text{in particular}\qquad |S|\le\Big\lfloor\frac1\epsilon\Big\rfloor .
--   $$
--
--   In the scheduling view of Appendix A.2, the capacity for a guessed makespan $T$ is $C_k=T\,w_k$, and the jobs are the items with sizes $v_i(e)$. Each machine then carries at most $\lfloor 1/\epsilon\rfloor$ large jobs. Combined with rounding the large sizes to a constant number of classes ([cost perturbation](p2m:theorem/bd71017c-8181-5aba-bce5-5b409d528bc0)), the number of possible machine configurations is a constant for fixed $\epsilon$. This is what makes the dynamic program of the relaxed decision procedure polynomial. Small jobs are then added greedily ([small_jobs_greedy_packing](p2m:theorem/279937f5-2a90-5524-8c5a-f05f0a6ad253)).
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (p. 29): PTAS of [21] for WMMS_i; [21] Hochbaum & Shmoys, SIAM J. Comput. 17(3):539-551, 1988, large-job phase of the dual approximation algorithm.

import Mathlib

namespace ChoresWMMS

open Finset

theorem large_jobs_per_machine {M : Type} (S : Finset M) (p : M → ℝ) (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε)
    (hlarge : ∀ e ∈ S, ε * C < p e) (hfit : ∑ e ∈ S, p e ≤ C) :
    (S.card : ℝ) * ε < 1 ∧ S.card ≤ ⌊1 / ε⌋₊ := by sorry

end ChoresWMMS
