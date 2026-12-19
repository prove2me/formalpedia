-- Prove2me | Theorems.hex_b6.hex_f3.Thm_MixedPB_ejr_k_succ_does_not_imply_ejr_k
-- name    : MixedPB.ejr_k_succ_does_not_imply_ejr_k
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:33:38.551326+00:00
-- url     : https://prove2.me/theorems/b6f329e6-ee8a-58b0-a137-fce537e77f33
-- title:
--   EJR up to $k+1$ projects does not imply EJR up to $k$ projects
-- statement:
--   For every $k\in\mathbb N$, budget EJR up to $k+1$ projects does not imply budget EJR up to $k$ projects (Definition 15), already for $\alpha=1$ and a single voter. Hence every arrow EJR$k$ $\Rightarrow$ EJR$(k+1)$ in the EJR chain of Figure 7 is strict.
--
--   Consider one voter ($n=1$) who approves $k+1$ projects, each of cost $1$, with budget $B=k+\tfrac12$, and the empty outcome $P^*=\emptyset$. Then
--   1. $P^*$ satisfies $1$-budget EJR$(k+1)$, and
--   2. $P^*$ violates $1$-budget EJR$k$.
--
--   Recall that a pair $(N',T)$ satisfies the EJR$k$ condition if $|T\cap P^*|>|T|-k$, or some member $i\in N'$ has a set $Q$ of at most $k$ approved unselected projects with
--   $$
--   c(T)<c(A_i\cap P^*)+c(Q).
--   $$
--   Every cohesive set $T$ has $c(T)=|T|\le k+\tfrac12$, so $|T|\le k$, and the first alternative holds for $k+1$. For $k$, the cohesive set $T$ of $k$ projects fails both alternatives: $|T\cap P^*|=0=|T|-k$, and any $Q$ with $|Q|\le k$ has $c(Q)\le k=c(T)$.
--
--   **Formalization Note** EJR$k$ is `EJRk` from `Def_MixedPB_EJRVariants`; its first alternative is compared in $\mathbb Z$. The projects are `Fin (k+1)`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix B, Definition 15 (EJR up to k projects) and Figure 7 (EJR variant hierarchy). Strictness complement to MixedPB.figure_7_ejr_variant_implications.

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem ejr_k_succ_does_not_imply_ejr_k (k : ℕ) :
    ∃ (I : Instance 1 (Fin (k + 1))) (Pstar : Finset (Fin (k + 1))),
      EJRk I 1 (k + 1) Pstar ∧ ¬ EJRk I 1 k Pstar := by sorry

end MixedPB
