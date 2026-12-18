-- Prove2me | Theorems.hex_88.hex_26.Thm_ChoresWMMS_claim_13_step
-- name    : ChoresWMMS.claim_13_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:59:16.419491+00:00
-- url     : https://prove2.me/theorems/882625f1-2b6e-5c04-b354-b7945ae96444
-- title:
--   Claim 13, inductive step: the ratio of $G_p$ is at least $2-\frac4\Delta+\beta_p-\beta_{p-1}$
-- statement:
--   This is the group estimate in the inductive step of the proof of Claim 13 (Appendix C.1), and the source of the constraints $\alpha_p\ge2-\frac4\Delta+\beta_p-\beta_{p-1}$ in the final step of Theorem 4.
--
--   Let $0<\epsilon<1$, let $k>4/\epsilon^2$ be an integer, $\Delta=2^k$, and consider the instance of Theorem 4. Fix a group $G_p$ with $2\le p\le k-1$. Its agents have cost function $v_p$ and total weight $W_p=2^{p-2}$. Let $T_{p+1}=B_{p+1}\cap M_{p+1}$. Then:
--
--   1. $v_p(M^2_p)=W_p$;
--   2. $v_p(M^2_{p+1})=W_p$;
--   3. $v_p(T_{p+1})\ge\bigl(1-\frac4\Delta\bigr)W_p$;
--   4. consequently, for all real $\beta_{p-1},\beta_p$,
--   $$
--   \frac{(1-\beta_{p-1})\,v_p(M^2_p)+v_p(T_{p+1})+\beta_p\,v_p(M^2_{p+1})}{W_p}\;\ge\;2-\frac4\Delta+\beta_p-\beta_{p-1}.
--   $$
--
--   In the proof, this is the average cost ratio of $G_p$ when $G_p$ holds a $(1-\beta_{p-1})$-fraction of $M^2_p$, all of $T_{p+1}$, and a $\beta_p$-fraction of $M^2_{p+1}$.
--
--   **Formalization Note.** $T_{p+1}$ is the set of items $x$ with `T4.inB (p+1) x = true` and `T4.itemGroup x = p + 1`, and $W_p$ is written as $2^{p-2}$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.1, p. 33, proof of Claim 13 (inductive step display) and the LP constraints alpha_i >= 2 - 4/Delta + beta_i - beta_{i-1}

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem claim_13_step (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k)
    (p : ℕ) (hp2 : 2 ≤ p) (hpk : p ≤ k - 1) (βprev βp : ℝ) :
    (∑ x ∈ Finset.univ.filter (fun x : T4Item k => T4.isM2 p x = true), T4.cost k p x) =
        2 ^ (p - 2) ∧
      (∑ x ∈ Finset.univ.filter (fun x : T4Item k => T4.isM2 (p + 1) x = true), T4.cost k p x) =
        2 ^ (p - 2) ∧
      (1 - 4 / (2 : ℝ) ^ k) * 2 ^ (p - 2) ≤
        ∑ x ∈ Finset.univ.filter
          (fun x : T4Item k => T4.inB (p + 1) x = true ∧ T4.itemGroup x = p + 1), T4.cost k p x ∧
      2 - 4 / (2 : ℝ) ^ k + βp - βprev ≤
        ((1 - βprev) * (∑ x ∈ Finset.univ.filter (fun x : T4Item k => T4.isM2 p x = true),
            T4.cost k p x) +
          (∑ x ∈ Finset.univ.filter
            (fun x : T4Item k => T4.inB (p + 1) x = true ∧ T4.itemGroup x = p + 1), T4.cost k p x) +
          βp * (∑ x ∈ Finset.univ.filter (fun x : T4Item k => T4.isM2 (p + 1) x = true),
            T4.cost k p x)) / 2 ^ (p - 2) := by sorry

end ChoresWMMS
