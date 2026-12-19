-- Prove2me | Theorems.hex_53.hex_8c.Thm_MixedPB_theorem_3_fails_for_groups_of_k_plus_one
-- name    : MixedPB.theorem_3_fails_for_groups_of_k_plus_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:17:31.773019+00:00
-- url     : https://prove2.me/theorems/538ce4a2-2015-5560-bd5e-a6f210b82dd2
-- title:
--   Theorem 3 for EJR+ up to $k$ projects fails for groups of $k+1$ voters
-- statement:
--   **For every $k\ge1$, Theorem 3's guarantee for EJR+ up to $k$ projects fails for some group of $k+1$ voters.**
--
--   Fix $k\ge1$. The following claim is false: for every instance, after Greedy (here: standard Greedy, from $\emptyset$, with budget $B_G\ge0$) with outcome $P_0$, Equal-Split payments $\pi$, any pre-allocation profile $b$ (Definition 7), the minimum voter budget share $\alpha_E=\alpha^{\mathrm{Equal\text{-}Split}}$ (Definition 9), and any MES outcome $P^*$ with cost satisfaction from $P_0$, every nonempty group $N'$ with $|N'|\le k+1$ and every set $Q$ of $k$ projects approved by all of $N'$ and not in $P^*$ have a member $i$ with
--   $$
--   c(A_i\cap P^*)+c(Q)>\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--
--   **Counterexample.** Let $C=(k+1)^3$ and $L=kC$. There are $n=3k+2$ voters: $j$, $k$ *members*, a voter $o$, $k$ $G$-outsiders and $k$ $F$-outsiders. The projects are:
--
--   1. $F$, cost $(k+1)(L-k-q)$, approved by $j$ and the $F$-outsiders;
--   2. $q$, cost $C-(k+1)$, approved by $j$;
--   3. $G$, cost $(k+1)(L-k^3)$, approved by $o$ and the $G$-outsiders;
--   4. $E$, cost $k^2C$, approved by the members and $o$;
--   5. $p_1,\dots,p_k$, cost $C$ each, approved by $j$ and the members.
--
--   Greedy with $B_G=c(F)+c(G)+c(q)$ selects $F$ and $G$ (tied at support $k+1$) and then $q$. Equal-Split and rebalancing give water level $L$, with $b_j=k$ and $b_o=k^3$. MES buys $E$ at the rate $(C-k)/(kC)$, which ties with the $p_t$, and $o$ contributes all of its budget. Afterwards no $p_t$ is affordable.
--
--   For $N'=\{j\}\cup\text{members}$ ($|N'|=k+1$) and $Q=\{p_1,\dots,p_k\}$, every member $i$ of $N'$ has $c(A_i\cap P^*)+c(Q)=(k+1)L=\alpha_E|N'|B/n$.
--
--   Together with [the positive result](p2m:theorem/5d185cd3-05c0-5d96-8542-036231570b7a), which shows the guarantee holds for all groups of at most $k$ voters, this pins down the exact group-size threshold $k$ for every $k$. For $k=2$ this recovers [the groups-of-three counterexample](p2m:theorem/07928ecc-3f1b-5b46-b52c-0026a94096c2) of Theorem 3 of the source (PDF p. 12).
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (PDF p. 12) and its proof (Appendix A); Definitions 7-9

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_fails_for_groups_of_k_plus_one (k : ℕ) (hk : 1 ≤ k) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar)
      (N' : Finset (Fin n)) (hne : N'.Nonempty) (hcard : N'.card ≤ k + 1)
      (Q : Finset P) (hQ : Q ⊆ commonApproved I N' \ Pstar) (hQc : Q.card = k),
      ∃ i ∈ N', αE * (N'.card : ℝ) * I.budget / (n : ℝ) <
        costSatisfaction I i Pstar + costSet I Q) := by sorry

end MixedPB
