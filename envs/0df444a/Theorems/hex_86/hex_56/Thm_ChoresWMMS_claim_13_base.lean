-- Prove2me | Theorems.hex_86.hex_56.Thm_ChoresWMMS_claim_13_base
-- name    : ChoresWMMS.claim_13_base
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:54:12.163487+00:00
-- url     : https://prove2.me/theorems/865628d7-a4fc-5e1c-a1a4-453a33cc4ee1
-- title:
--   Claim 13, base case: $v_1(B_2)=\frac32-\frac1\Delta$, $v_1(M_2^2)=\frac12$, so $\beta_1=1$ forces ratio $>2-\epsilon$
-- statement:
--   This is the base case $i=1$ of the induction proving Claim 13 (Appendix C.1).
--
--   Let $0<\epsilon<1$, let $k>4/\epsilon^2$ be an integer, $\Delta=2^k$, and consider the instance of Theorem 4. Let $v_1$ be the cost function of the single agent of $G_1$, whose weight is $W_1=w_1=1$. Then:
--
--   1. the items of $B_2=M_1\cup T_2$ cost
--   $$
--   v_1(B_2)=\frac32-\frac1\Delta ;
--   $$
--   2. the items of $M^2_2$ cost $v_1(M^2_2)=\tfrac12$;
--   3. consequently, if $\beta_1=1$, i.e. $G_1$ receives all of $M^2_2$ as well as $B_2$ (Observation 1), then $G_1$'s cost ratio satisfies
--   $$
--   \frac{v_1(B_2)+\beta_1v_1(M^2_2)}{W_1}=2-\frac1\Delta>2-\epsilon .
--   $$
--
--   This is the contradiction that gives $\beta_1<1$ in the proof of Claim 13.
--
--   **Formalization Note.** The paper writes the ratio as $1+w_2(\tfrac12n_2-m_1)+\tfrac{\beta_1}{2}=\tfrac32-w_2m_1+\tfrac{\beta_1}{2}$. Here $w_2=1/n_2=1/\Delta$ and $m_1=1$, so $w_2m_1=1/\Delta$, which is the value stated above. The costs are `T4.cost k 1`, and $B_2$ and $M^2_2$ are `T4.inB 2` and `T4.isM2 2`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.1, pp. 33, proof of Claim 13, base case (display (v1(B2)+beta1 v1(M2_2))/W1 = 1 + w2(n2/2 - m1) + beta1/2 w2 n2)

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem claim_13_base (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k) :
    (∑ x ∈ Finset.univ.filter (fun x : T4Item k => T4.inB 2 x = true), T4.cost k 1 x) =
        3 / 2 - 1 / (2 : ℝ) ^ k ∧
      (∑ x ∈ Finset.univ.filter (fun x : T4Item k => T4.isM2 2 x = true), T4.cost k 1 x) = 1 / 2 ∧
      ∀ β₁ : ℝ, β₁ = 1 → 2 - ε < (3 / 2 - 1 / (2 : ℝ) ^ k) + β₁ * (1 / 2) := by sorry

end ChoresWMMS
