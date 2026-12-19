-- Prove2me | Theorems.hex_8d.hex_df.Thm_ChoresWMMS_claim_13_lp_first
-- name    : ChoresWMMS.claim_13_lp_first
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:58:41.480201+00:00
-- url     : https://prove2.me/theorems/8ddf73b1-7081-5e1f-8154-98abd33c2b51
-- title:
--   Theorem 4 LP first constraint: $\alpha_1\ge\frac32-\frac1{n_2}+\frac{\beta_1}2$
-- statement:
--   This is the first constraint of the linear program that closes the proof of Theorem 4 (Appendix C.1, pp. 33–34), with the value that the base case of Claim 13 actually yields.
--
--   Let $0<\epsilon<1$, let $k>4/\epsilon^2$, and let $\Delta=2^k$, so that $n_2=\Delta$. Let $X$ be a fractional allocation of the Theorem 4 instance, and let $\beta_1$ be the fraction of $M^2_2$ held by the single agent of $G_1$. Assume that the items of $B_2=M_1\cup T_2$ are held only by $G_1$. In the paper this follows from Observation 1. Then some agent $a\in G_1$ satisfies
--
--   $$
--   \frac{v_1(X_a)}{w_1}\ \ge\ v_1(B_2)+\beta_1\,v_1(M^2_2)\ =\ \frac32-\frac1{2^k}+\frac{\beta_1}2,
--   $$
--
--   so that $\alpha_1\ge\frac32-\frac1{n_2}+\frac{\beta_1}2$. Since $G_1$ consists of a single agent of weight $w_1=1$, this agent is $a_1$.
--
--   The paper's linear program writes this constraint as $\alpha_1\ge1+(\frac12-\frac1{3n_2})+\frac12\beta_1$. The value $v_1(B_2)=1+w_2(\frac12n_2-m_1)=\frac32-\frac1{n_2}$ is smaller than $\frac32-\frac1{3n_2}$, so the printed inequality "$\frac32-w_2m_1+\frac{\beta_1}2>\frac32-\frac1{3n_2}+\frac{\beta_1}2$" is reversed. The corrected constraint still exceeds $2-\epsilon$ when $\beta_1=1$, so the argument is unaffected.
--
--   **Formalization Note** `fracCost (thm4Instance k) X a` is $v_1(X_a)$, `T4.weight k 1` is $w_1=1$, `betaShare k X 1` is $\beta_1$, and `T4.inB 2 e` means $e\in B_2$. The proof uses the platform theorems `ChoresWMMS.claim_13_base` (values $v_1(B_2)$ and $v_1(M^2_2)$), `ChoresWMMS.group_average_ratio` and `ChoresWMMS.thm4_instance_counts`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.1, pp. 33-34: base case of Claim 13 ('(v_1(B_2) + β_1 v_1(M_2^2))/W_1 = ... = 3/2 - w_2 m_1 + β_1/2') and the closing linear program, constraint 'α_1 ≥ 1 + (1/2 - 1/(3n_2)) + 1/2 β_1'.

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem claim_13_lp_first (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k)
    (X : FractionalAllocation (T4Agent k) (T4Item k))
    (hzB : ∀ a e, T4.inB 2 e = true → T4.agentGroup a ≠ 1 → X.f a e = 0) :
    ∃ a, T4.agentGroup a = 1 ∧
      3 / 2 - 1 / (2 : ℝ) ^ k + betaShare k X 1 * (1 / 2) ≤
        fracCost (thm4Instance k) X a / T4.weight k 1 := by sorry

end ChoresWMMS
