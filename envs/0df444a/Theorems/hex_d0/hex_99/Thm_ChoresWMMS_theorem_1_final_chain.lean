-- Prove2me | Theorems.hex_d0.hex_99.Thm_ChoresWMMS_theorem_1_final_chain
-- name    : ChoresWMMS.theorem_1_final_chain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:21:47.085149+00:00
-- url     : https://prove2.me/theorems/d099a4b4-7143-5774-954d-0d67aecb64a2
-- title:
--   Theorem 1 final chain: $v_i(A_i\setminus M^4\setminus M^2)\le 2\alpha\,\mathrm{WMMS}_i(I_1)\le 4\alpha\,\mathrm{WMMS}_i(I)$
-- statement:
--   This is the last inequality chain in the proof of Theorem 1 (Appendix A.1, p. 28):
--
--   $$
--   v_i(A_i\setminus M^4\setminus M^2)\;\le\;2\alpha\,\mathrm{WMMS}_i(I_1)\;\le\;4\alpha\,\mathrm{WMMS}_i(I).
--   $$
--
--   Let $I=(N,M,w,v)$ be an instance with positive weights and nonnegative costs. Let $I_1$ be obtained from $I$ by rounding every weight up to the nearest power-of-$\tfrac12$ fraction of the largest weight, with the costs unchanged. For each agent $a_j$, let $B^j$ be a WMMS-defining partition of $a_j$ in $I_1$. Let $I_2=(N,M\cup M^2,w',v')$ be the compensated instance of the step $I_1\to I_2$: for each agent $a_j$ and bundle index $l$ there is an item $e^j_l\in M^2$ with
--   $$v'_j(e^j_l)=\frac{\mathrm{WMMS}_j(I_1)}{w'_j}\,w'_l-v_j(B^j_l),$$
--   which every other agent values at $0$.
--
--   Let $\alpha\ge1$ and let $A$ be an allocation of $M\cup M^2$. If agent $a_i$ satisfies $v'_i(A_i)\le2\alpha\,\mathrm{WMMS}_i(I_2)$, as the earlier steps of the chain give, then:
--
--   1. $v_i(A_i\setminus M^2)\le2\alpha\,\mathrm{WMMS}_i(I_1)$;
--   2. $v_i(A_i\setminus M^2)\le4\alpha\,\mathrm{WMMS}_i(I)$.
--
--   So the original items that $a_i$ receives cost it at most $4\alpha$ times its WMMS in the original instance, which is the conclusion of Theorem 1.
--
--   **Formalization Note** $I_1$ is `roundWeights I` and $I_2$ is `addWMMSCompensation (roundWeights I) B`, whose items are `M ⊕ (N × N)`. The set $A_i\setminus M^2$ is `univ.filter fun e => A (Sum.inl e) = i`. The bound on $A_i$ in $I_2$ is stated with the factor $2\alpha$ that Claims 11 and 12 produce from an $\alpha$-WMMS allocation of $I_5$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.1, Proof of Theorem 1, p. 28: 'v_i(A_i \ M4 \ M2) <= 2alpha WMMS_i(I1) <= 4alpha WMMS_i(I)' (uses Claims 9 and 10, pp. 26-27).

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

namespace ChoresWMMS

open Finset

theorem theorem_1_final_chain {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (B : N → M → N)
    (hB : ∀ i, IsWMMSDefining (roundWeights I) i (B i)) (α : ℝ) (hα : 1 ≤ α)
    (A : M ⊕ (N × N) → N) (i : N)
    (h : (addWMMSCompensation (roundWeights I) B).cost i (bundle A i) ≤
      2 * α * WMMS (addWMMSCompensation (roundWeights I) B) i) :
    (roundWeights I).cost i (univ.filter fun e => A (Sum.inl e) = i) ≤
        2 * α * WMMS (roundWeights I) i ∧
    I.cost i (univ.filter fun e => A (Sum.inl e) = i) ≤ 4 * α * WMMS I i := by sorry

end ChoresWMMS
