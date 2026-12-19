-- Prove2me | Theorems.hex_53.hex_55.Thm_ChoresWMMS_RatInstance_wmms_rational_witness
-- name    : ChoresWMMS.RatInstance.wmms_rational_witness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:30:39.713332+00:00
-- url     : https://prove2.me/theorems/53557ed8-8d1c-574f-ba68-fdd92c68e9f8
-- title:
--   $\mathrm{WMMS}_i=w_i\,v_i(A_j)/w_j\in\mathbb Q$ is attained on rational instances
-- statement:
--   On a rational instance every WMMS value is attained, and it is an explicit rational number.
--
--   Let $I$ be a rational instance (rational weights $w_k$ and costs $v_i(e)$) and let $i$ be an agent. There are an allocation $A=(A_1,\dots,A_n)$ and an agent $j$ such that:
--
--   1. $A$ is a WMMS-defining partition for agent $i$: for every allocation $B$ and every agent $k$,
--   $$
--   \frac{v_i(A_k)}{w_k}\ \le\ \max_{l}\frac{v_i(B_l)}{w_l};
--   $$
--   2. the WMMS value is the rational number
--   $$
--   \mathrm{WMMS}_i=\frac{w_i\,v_i(A_j)}{w_j}=\frac{w_i}{w_j}\sum_{e\in A_j}v_i(e)\ \in\ \mathbb Q .
--   $$
--
--   Appendix A.2 computes $\mathrm{WMMS}_i$ as $w_i$ times the minimum makespan of scheduling the jobs $v_i(e)$ on machines of speeds $w_1,\dots,w_n$. This lemma makes explicit that the optimum is attained by a schedule, so the value the PTAS approximates is a rational number of the stated form. In particular its numerator and denominator are bounded by sums and products of the input numbers.
-- source:
--   arXiv:2510.06581v2, Section 2 (p. 5) definition of WMMS_i = w_i min_A max_j v_i(A_j)/w_j, and Appendix A.2 (p. 29): computing WMMS_i equals computing the minimum makespan on related machines.

import Definitions.hex_21.hex_44.Def_ChoresWMMS_Complexity

namespace ChoresWMMS.RatInstance

open Finset

theorem wmms_rational_witness (I : RatInstance) (i : Fin (I.nPred + 1)) :
    ∃ (A : Fin I.m → Fin (I.nPred + 1)) (j : Fin (I.nPred + 1)),
      (∀ B : Fin I.m → Fin (I.nPred + 1), ∀ k : Fin (I.nPred + 1),
        I.toInstance.cost i (bundle A k) / I.toInstance.w k ≤ unfairness I.toInstance i B) ∧
      WMMS I.toInstance i =
        ((I.w i * (∑ e ∈ bundle A j, I.v i e) / I.w j : ℚ) : ℝ) := by sorry

end ChoresWMMS.RatInstance
