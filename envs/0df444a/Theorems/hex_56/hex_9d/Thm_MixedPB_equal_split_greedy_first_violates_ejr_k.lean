-- Prove2me | Theorems.hex_56.hex_9d.Thm_MixedPB_equal_split_greedy_first_violates_ejr_k
-- name    : MixedPB.equal_split_greedy_first_violates_ejr_k
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:29:59.14059+00:00
-- url     : https://prove2.me/theorems/569db189-d411-5611-984b-8623b307e5a8
-- title:
--   Equal-Split MES after Greedy violates $\alpha$-budget EJR up to $k$ for every $k$
-- statement:
--   **Equal-Split MES after Greedy can violate $\alpha$-budget EJR up to $k$ projects, for every $k\ge1$.**
--
--   Fix an integer $k\ge1$. There is a participatory budgeting instance $I$ with $n$ voters, approval sets $A_i$, project costs $c$ and total budget $B$, together with a Greedy budget $B_{\mathrm G}>0$, an MES budget $B_{\mathrm{MES}}\ge B_{\mathrm G}$ and an available budget share $\alpha$, such that the following all hold.
--
--   1. $P_0$ is an outcome of Greedy with budget $B_{\mathrm G}$, started from the empty set, with ties broken in favor of large projects.
--   2. The rule input is admissible: $0<B_{\mathrm{MES}}\le B$ and $c(P_0)\le B_{\mathrm{MES}}$. Moreover, $B_{\mathrm{MES}}=c(P_0)+\alpha B$.
--   3. $\pi$ is the Equal-Split pre-allocation of $P_0$ (Method 3). Each voter pays $c(p)/|N_p|$ for every approved project $p\in P_0$.
--   4. $b$ is a pre-allocation profile for $(P_0,\alpha,\pi)$ (Definition 7). The voter budgets $b_i\ge0$ total $\alpha B$ and maximize the minimum endowment $\min_i(\pi_i+b_i)$.
--   5. $P^*$ is an outcome of MES with cost satisfaction, started from $P_0$ with budgets $b$, with ties broken in favor of large projects.
--   6. $P^*$ does **not** satisfy $\alpha$-budget EJR up to $k$ projects (Definition 15). That is, some $\alpha$-budget $T$-cohesive group $N'$ has
--   $$
--   |T\cap P^*|\le |T|-k,
--   $$
--   and for every $i\in N'$ and every $Q\subseteq A_i\setminus P^*$ with $|Q|\le k$,
--   $$
--   c(A_i\cap P^*)+c(Q)\le c(T).
--   $$
--
--   Theorem 4 of the source states this with the Greedy-first restriction only when $k=1$ or when the pre-allocation method is MES-Style. For Equal-Split and general $k$, it gives a violation only for an arbitrary pre-selected set (Proposition 4 of the appendix). The present statement shows that the restriction $k=1$ is unnecessary for Equal-Split: a Greedy pre-selection gives no protection against violations of $\alpha$-budget EJR up to $k$ projects, for any $k$.
--
--   **Formalization Note** The witness instance uses $L=k(k+1)(k+2)$. There are $k^2+3k$ small projects of cost $(k+1)^2$, approved by one voter $j$ and $k+1$ members. A project $F$ of cost $k^2(k+2)^2$ is approved by $j$ and $k+1$ outsiders. A project $q$ of cost $k(k+2)$ is approved by $j$ alone, and a project $E$ of cost $(k+1)L$ is approved by the members. In addition, $(k+3)(k+1)^2$ voters approve nothing. Greedy takes $F$ (tied in support with the small projects but larger) and then $q$. MES takes $E$ (tied in rate with the small projects but larger). The group $\{j\}\cup\text{members}$ with $T$ the small projects witnesses the violation, with $c(A_i\cap P^*)+k(k+1)^2=c(T)$ for every member of the group.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, arXiv:2606.23320v2 (2026): Theorem 4 (thm:violations), strengthening its Greedy-first clause from k=1 to all k for Equal-Split; Definitions 7, 15; Method 3; Proposition 4 (prop:equal_split_not_EJRk) of the appendix

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

theorem equal_split_greedy_first_violates_ejr_k (k : ℕ) (hk : 1 ≤ k) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (B_G B_MES α : ℝ)
      (P₀ Pstar : Finset (Fin m)) (π b : Fin n → ℝ),
      0 < B_G ∧ B_G ≤ B_MES ∧ IsLargeTieGreedyOutcome I B_G ∅ P₀ ∧
      AdmissibleRuleInput I B_MES P₀ ∧ B_MES = costSet I P₀ + α * I.budget ∧
      IsEqualSplitPayment I P₀ π ∧ IsPreallocationProfile I P₀ α π b ∧
      IsLargeTieMESOutcome I I.cost P₀ b Pstar ∧ ¬ EJRk I α k Pstar := by sorry

end MixedPB
