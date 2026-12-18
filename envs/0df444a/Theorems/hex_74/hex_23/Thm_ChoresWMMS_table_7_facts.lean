-- Prove2me | Theorems.hex_74.hex_23.Thm_ChoresWMMS_table_7_facts
-- name    : ChoresWMMS.table_7_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:36:00.204605+00:00
-- url     : https://prove2.me/theorems/7423a626-e252-5fbe-9296-d09b7b88ef8f
-- title:
--   Table 7 instance: $\sum_i w_i=1$, $v_i(M)=1$, $\mathrm{WMMS}_1=1/\alpha$, $\mathrm{WMMS}_i=1/(n\alpha^2)$
-- statement:
--   These are the facts about the instance of Theorem 5 that Appendix C.2 says "can be verified".
--
--   Let $n\ge2$, let $\alpha=\frac{n+\sqrt{5n^2-4n}}{2n}$, and let $I$ be the instance of Table 7, with agents $a_1,\dots,a_n$ and items $M_1\cup M_2\cup M_3$. Then:
--
--   1. $I$ is a valid instance: weights are positive and costs are nonnegative.
--   2. The weights sum to one: $\sum_{i=1}^n w_i=1$.
--   3. Every agent's total cost is one: $v_i(M)=1$ for all $i$.
--   4. The maximin shares are
--   $$
--   \mathrm{WMMS}_1=\frac1\alpha,\qquad \mathrm{WMMS}_i=\frac1{n\alpha^2}\quad(i\ge2).
--   $$
--   That is, $\mathrm{WMMS}_i=w_i$ for every agent.
--
--   The proof of Theorem 5 starts from these facts and then compares every allocation against the shares.
--
--   **Formalization Note.** The instance is the published definition `ChoresWMMS.t5I n`, with $a_1$ the agent of index $0$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.2, p. 34, Table 7 and the sentence 'It can be verified that sum w_i = 1, v1(M) = v2(M) = 1, WMMS1 = 1/alpha and WMMSi = 1/(n alpha^2)'

import Definitions.hex_00.hex_25.Def_ChoresWMMS_Theorem5Instance

namespace ChoresWMMS

open Finset

theorem table_7_facts (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    (t5I n).Valid ∧ (∑ a, (t5I n).w a = 1) ∧ (∀ a, (t5I n).cost a univ = 1) ∧
      (∀ a : Fin n, a.val = 0 → WMMS (t5I n) a = 1 / t5α n) ∧
      (∀ a : Fin n, a.val ≠ 0 → WMMS (t5I n) a = 1 / (n * t5α n ^ 2)) := by sorry

end ChoresWMMS
