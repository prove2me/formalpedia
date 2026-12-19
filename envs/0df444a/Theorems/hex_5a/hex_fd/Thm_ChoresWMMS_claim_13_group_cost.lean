-- Prove2me | Theorems.hex_5a.hex_fd.Thm_ChoresWMMS_claim_13_group_cost
-- name    : ChoresWMMS.claim_13_group_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:49:54.825954+00:00
-- url     : https://prove2.me/theorems/5afd4b7b-a679-5ee8-899b-6e4d0fd9c382
-- title:
--   Claim 13: cost of $G_p$ is at least $(1-\beta_{p-1})v_p(M^2_p)+v_p(T_{p+1})+\beta_p v_p(M^2_{p+1})$
-- statement:
--   This is the cost lower bound for group $G_p$ in the induction step of Claim 13 (Appendix C.1, p. 33). It is the numerator of the paper's estimate
--
--   $$
--   \frac{(1-\beta_{p-1})\,v_p(M^2_p)+v_p(T_{p+1})+\beta_p\,v_p(M^2_{p+1})}{W_p}.
--   $$
--
--   Consider the Theorem 4 instance with $\Delta=2^k$, a fractional allocation $X$ with fractions $f(a,e)$, and the shares $\beta_i$ of $M^2_{i+1}$ held by $G_i$. Let $2\le p$ and $p+1\le k$, and assume:
--
--   1. the items of $M^2_p$ are held only by agents of $G_{p-1}\cup G_p$;
--   2. the items of $T_{p+1}$ are held only by agents of $G_p$.
--
--   Then the total cost of the agents of $G_p$ is at least
--
--   $$
--   (1-\beta_{p-1})\,v_p(M^2_p)+v_p(T_{p+1})+\beta_p\,v_p(M^2_{p+1})\;\le\;\sum_{a\in G_p}\sum_{e\in M}v_p(e)\,f(a,e).
--   $$
--
--   In the paper, both hypotheses follow from Observations 1 and 2 under the induction hypothesis $\beta_i<1$ for $i<p$: "each item in $T_{p+1}$ is allocated to agents in $G_p$". The paper then says "the items allocated to $G_p$ can be divided into four parts: $1-\beta_{p-1}$ of the items in $M^2_p$, items in $T_{p+1}$, items in $M^2_{p+1}$, and other items", and the last part is ignored. Divided by $W_p$, this bound gives the constraint $\alpha_p\ge2-\frac4\Delta+\beta_p-\beta_{p-1}$ of the closing linear program.
--
--   **Formalization Note** $T_{p+1}$ is the set of items $e$ with `T4.inB (p+1) e` and `T4.itemGroup e = p+1`, the same set used in `ChoresWMMS.claim_13_step`. `fracCost` is the cost $\sum_e v_a(e)f(a,e)$ of an agent under $X$, and `betaShare` is $\beta_i$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.1, proof of Claim 13 (induction step), p. 33: 'each item in T_{p+1} is allocated to agents in G_p. As such, the items allocated to G_p can be divided into four parts ... ignoring the potential last part of items: ((1 - β_{p-1}) v_p(M_p^2) + v_p(T_{p+1}) + β_p v_p(M_{p+1}^2)) / W_p'.

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem claim_13_group_cost (k : ℕ) (X : FractionalAllocation (T4Agent k) (T4Item k)) (p : ℕ)
    (hp : 2 ≤ p) (hpk : p + 1 ≤ k)
    (hzM : ∀ a e, T4.isM2 p e = true → T4.agentGroup a ≠ p - 1 → T4.agentGroup a ≠ p →
      X.f a e = 0)
    (hzT : ∀ a e, (T4.inB (p + 1) e = true ∧ T4.itemGroup e = p + 1) → T4.agentGroup a ≠ p →
      X.f a e = 0) :
    (1 - betaShare k X (p - 1)) *
        (∑ e ∈ univ.filter (fun e : T4Item k => T4.isM2 p e = true), T4.cost k p e) +
      (∑ e ∈ univ.filter (fun e : T4Item k => T4.inB (p + 1) e = true ∧ T4.itemGroup e = p + 1),
        T4.cost k p e) +
      betaShare k X p *
        (∑ e ∈ univ.filter (fun e : T4Item k => T4.isM2 (p + 1) e = true), T4.cost k p e) ≤
    ∑ a ∈ univ.filter (fun a : T4Agent k => T4.agentGroup a = p),
      fracCost (thm4Instance k) X a := by sorry

end ChoresWMMS
