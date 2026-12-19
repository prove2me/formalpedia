-- Prove2me | Theorems.hex_b9.hex_4c.Thm_MixedPB_theorem_3_ejr_plus_k_fails_for_every_k
-- name    : MixedPB.theorem_3_ejr_plus_k_fails_for_every_k
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:57:52.483582+00:00
-- url     : https://prove2.me/theorems/b94cf6da-6373-53d9-b10f-1489701676c6
-- title:
--   Theorem 3 fails for EJR+ up to $k$ projects, for every $k \ge 1$
-- statement:
--   **The factor $\alpha_E$ in Theorem 3 fails for EJR+ up to $k$ projects, for every $k\ge1$.**
--
--   Fix $k\ge1$. The following claim is false: for every instance, after Greedy (here: standard Greedy, from $\emptyset$, with budget $B_G\ge0$) with outcome $P_0$, Equal-Split payments $\pi$, any pre-allocation profile $b$ (Definition 7), the minimum voter budget share $\alpha_E=\alpha^{\mathrm{Equal\text{-}Split}}$ (Definition 9), and any MES outcome $P^*$ with cost satisfaction from $P_0$, the outcome $P^*$ satisfies $\alpha_E$-budget EJR+ up to $k$ projects.
--
--   **Counterexample.** Take $n=2k+3$ voters: a voter $j$, $k+1$ *members* and $k+1$ *outsiders*. The projects are:
--
--   1. $F$, cost $(k+2)k^2$, approved by $j$ and the outsiders;
--   2. $q$, cost $k$, approved by $j$ only;
--   3. $E$, cost $k(k+1)^2$, approved by the members;
--   4. $p_1,\dots,p_k$, cost $k+1$ each, approved by $j$ and the members.
--
--   The budget is $B=k(k+2)(2k+1)+k$ and Greedy's budget is $B_G=c(F)+c(q)$.
--
--   Greedy selects $F$ (tied with the $p_t$ at $k+2$ supporters) and then $q$, so $P_0=\{F,q\}$. Equal-Split charges $j$ exactly $k^2+k$, the outsiders $k^2$ and the members nothing. Rebalancing gives the water level $L=k(k+1)$, so $\alpha_E=nL/B$, with budgets $b_j=0$, $k(k+1)$ for each member and $k$ for each outsider. MES buys $E$ at rate $1/(k+1)$, tied with the $p_t$, and this exhausts the members' budgets. No $p_t$ is then affordable, so $P^*=\{F,q,E\}$.
--
--   For the group $N'$ of $j$ and the members ($|N'|=k+2$) and $Q=\{p_1,\dots,p_k\}$, every $i\in N'$ has
--   $$
--   c(A_i\cap P^*)+c(Q)=k(k+1)(k+2)=\alpha_E\,\frac{|N'|\,B}{n},
--   $$
--   so the strict inequality required by $\alpha_E$-budget EJR+ up to $k$ projects fails for all members of $N'$.
--
--   Theorem 3 of the source claims this guarantee for $k=2$. Together with [the positive result](p2m:theorem/b658d22f-a0eb-5b7d-a6a2-3aa968e6fefb) ($\alpha_E\frac{k-2}{k-1}$-budget EJR+ up to $k$ projects), this shows that $\alpha_E$ is the limit of the attainable factor but is never reached.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (PDF p. 12) and its proof (Appendix A); Definitions 7-9

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_ejr_plus_k_fails_for_every_k (k : ℕ) (hk : 1 ≤ k) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar),
      EJRPlusK I αE k Pstar) := by sorry

end MixedPB
