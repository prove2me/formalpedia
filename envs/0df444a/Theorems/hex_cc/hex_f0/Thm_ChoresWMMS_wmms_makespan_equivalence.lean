-- Prove2me | Theorems.hex_cc.hex_f0.Thm_ChoresWMMS_wmms_makespan_equivalence
-- name    : ChoresWMMS.wmms_makespan_equivalence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:17:02.259002+00:00
-- url     : https://prove2.me/theorems/ccf00c3a-c391-5cfa-8941-2b9128ec2de6
-- title:
--   $\mathrm{WMMS}_i = w_i\cdot$ minimum makespan on related machines
-- statement:
--   This is the observation in the proof of Theorem 2 (Appendix A.2) that computing a weighted maximin share is a makespan-minimization problem on related machines.
--
--   Fix an agent $a_i$ with additive cost function $v_i$. View each item $e$ as a job of workload $v_i(e)$, and each agent $a_j$ as a machine of speed $w_j$. For a job assignment $A=(A_1,\dots,A_n)$, machine $j$ finishes at time $v_i(A_j)/w_j$. The makespan is the largest finishing time,
--   $$
--   C_{\max}(A)=\max_{j\in[n]}\frac{v_i(A_j)}{w_j}.
--   $$
--
--   Then:
--
--   1. for every allocation $A$, the quantity $\max_j v_i(A_j)/w_j$ in the definition of $\mathrm{WMMS}_i$ is exactly the makespan $C_{\max}(A)$ of the corresponding schedule;
--   2. consequently,
--   $$
--   \mathrm{WMMS}_i=w_i\cdot\min_{A\in\mathcal A}\ \max_{j\in[n]}\frac{v_i(A_j)}{w_j}=w_i\cdot\min_{A\in\mathcal A}C_{\max}(A).
--   $$
--
--   So $\mathrm{WMMS}_i$ is $w_i$ times the optimal makespan of scheduling the jobs $\{v_i(e)\}_{e\in M}$ on machines with speeds $(w_j)_{j\in[n]}$. This is what makes the PTAS for scheduling on uniform machines applicable to approximating $\mathrm{WMMS}_i$.
--
--   **Formalization Note** The makespan is the published `HochbaumShmoys.Uniform.makespan`, used in `ChoresWMMS.wmms_ptas`, applied with job sizes $v_i(\cdot)$ and machine speeds $w$. The paper writes the objective as $\min_A\max_j v_i(A_j)$ with the speeds absorbed. The identity here keeps the speed division and the factor $w_i$ from the paper's definition $\mathrm{WMMS}_i=w_i\min_A\max_j v_i(A_j)/w_j$, and holds for every instance, with no positivity assumption.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.2 (Proof of Theorem 2), p. 29: 'Finding the WMMS value for an agent i is equivalent to computing the minimum makespan on related machines in a job scheduling problem. Each item e can be viewed as a job with workload v_i(e), and each agent with weight w can be viewed as a machine with speed w ... finding a schedule with minimum makespan amounts to computing min_A max_j v_i(A_j), which happens to be WMMS_i.' Definition of WMMS_i on p. 5.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model
import Definitions.hex_3e.hex_ed.Def_HochbaumShmoys_Uniform_Packing

namespace ChoresWMMS

open HochbaumShmoys.Uniform Finset

theorem wmms_makespan_equivalence {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (i : Fin n) :
    (∀ A : Fin m → Fin n, unfairness I i A = makespan (I.v i) I.w A) ∧
      WMMS I i = I.w i * (univ : Finset (Fin m → Fin n)).inf' univ_nonempty
        (fun A => makespan (I.v i) I.w A) := by sorry

end ChoresWMMS
