-- Prove2me | Theorems.hex_89.hex_f9.Thm_ChoresWMMS_wmms_equal_weights_proportional
-- name    : ChoresWMMS.wmms_equal_weights_proportional
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:11:07.069749+00:00
-- url     : https://prove2.me/theorems/89f96717-7c01-5d4e-ba27-f5a617c352a3
-- title:
--   Equal weights: WMMS = MMS; in general $\mu_i\ge w_iv_i(M)/\sum_jw_j$
-- statement:
--   WMMS reduces to MMS for equal weights and dominates the weighted proportional share (Introduction and Section 3).
--
--   Let $I=(N,M,w,v)$ be a chore instance with positive weights and nonnegative additive costs, and let $i\in N$. Then:
--
--   1. if all weights are equal, the weighted maximin share equals the classical maximin share:
--   $$
--   \mathrm{WMMS}_i=\min_{A}\max_{j\in N}v_i(A_j);
--   $$
--   2. in general, the weighted maximin share is at least the weighted proportional share:
--   $$
--   \mathrm{WMMS}_i\ \ge\ \frac{w_i\,v_i(M)}{\sum_{j\in N}w_j}.
--   $$
--
--   The first item is the remark that "when all weights are equal, WMMS reduces to the classical MMS notion". The second makes precise the relation to weighted proportionality: with normalized weights it reads $\mu_i\ge w_iv_i(M)$, which is the inequality $c_i(M)\le1$ of Lemma 3.3 for the normalized costs $c_{ih}=w_iv_{ih}/\mu_i$.
--
--   **Formalization Note** Allocations are maps from chores to agents, and minima and maxima range over the finite sets of all allocations and all agents.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 1, p. 2: 'When all weights are equal, WMMS reduces to the classical MMS notion. It is also closely related to weighted proportionality [25]'; Definition 3.1 eq. (1), p. 3; Lemma 3.3, p. 4: 'In particular, c_i(M) ≤ 1'.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wmms_equal_weights_proportional {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) (i : N) :
    ((∀ j k, I.w j = I.w k) →
      WMMS I i = (univ : Finset (M → N)).inf' univ_nonempty
        (fun A => univ.sup' univ_nonempty (fun j => I.cost i (bundle A j)))) ∧
    I.w i * I.cost i univ / ∑ j, I.w j ≤ WMMS I i := by sorry

end ChoresWMMS
