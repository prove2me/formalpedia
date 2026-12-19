-- Prove2me | Theorems.hex_4a.hex_49.Thm_ChoresWMMS_heaviest_agent_n_wmms
-- name    : ChoresWMMS.heaviest_agent_n_wmms
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:17:10.524869+00:00
-- url     : https://prove2.me/theorems/4a498465-56d7-52bf-8520-2db1b1f7fc1f
-- title:
--   Giving all chores to a heaviest agent is $n$-WMMS
-- statement:
--   The introduction (p. 2) and related work (p. 4) recall that "Aziz et al. [4] were the first to propose an $n$-approximation algorithm" for WMMS with chores. This was the baseline before the $O(\log n)$ and constant bounds that the paper improves on. This lemma shows that the factor $n$ is achieved by the simplest possible allocation.
--
--   Let $I=(N,M,w,v)$ have $n=|N|$ agents with positive weights and nonnegative costs, and let $a_h$ be an agent of maximum weight ($w_j\le w_h$ for all $j$). Then the allocation that gives **every** item to $a_h$ is $n$-WMMS:
--   $$
--   v_h(M)\le n\cdot\mathrm{WMMS}_h,\qquad v_i(\emptyset)=0\le n\cdot\mathrm{WMMS}_i\ (i\ne h).
--   $$
--
--   So an $n$-WMMS allocation always exists. The paper's 12-WMMS (and the platform's 6-WMMS) result is a constant-factor improvement over this trivial bound.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 1, p. 2 ('Aziz et al. [4] were the first to propose an n-approximation algorithm'); Section 1.2, p. 4 ('the best possible approximation ratio lies between 4/3 and n').

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem heaviest_agent_n_wmms {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hpos : ∀ j, 0 < I.w j)
    (hnn : ∀ i e, 0 ≤ I.v i e) (h : N) (hmax : ∀ j, I.w j ≤ I.w h) :
    IsApproxWMMS I (Fintype.card N) (fun _ => h) := by sorry

end ChoresWMMS
