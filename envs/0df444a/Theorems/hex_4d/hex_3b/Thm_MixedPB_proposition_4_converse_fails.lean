-- Prove2me | Theorems.hex_4d.hex_3b.Thm_MixedPB_proposition_4_converse_fails
-- name    : MixedPB.proposition_4_converse_fails
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:37:41.066016+00:00
-- url     : https://prove2.me/theorems/4d3bcc18-3b15-5ae0-8fc6-bf3c3d0080d0
-- title:
--   The converse of Proposition 4 fails: EJR$k$ does not imply EJR+$k$
-- statement:
--   The converse of Proposition 4 fails. For every $k\ge1$, $\alpha$-budget EJR up to $k$ projects (EJR$k$, Definition 15) does not imply $\alpha$-budget EJR+ up to any $k$ projects (EJR+$k$, Definition 8), already for $\alpha=1$ and a single voter.
--
--   Proposition 4 states that EJR+ up to any $k$ projects implies EJR up to $k$ projects. Consider one voter ($n=1$) with budget $B=1$ who approves $k+1$ projects:
--   1. $k$ cheap projects, each of cost $\tfrac1{2k}$;
--   2. one expensive project $e$ of cost $2$.
--
--   Take the empty outcome $P^*=\emptyset$. Then
--   - $P^*$ satisfies $1$-budget EJR$k$. Every cohesive set $T$ has $c(T)\le B=1<2=c(e)$, so the voter can use $Q=\{e\}$ (with $|Q|=1\le k$) in the second alternative of Definition 15.
--   - $P^*$ violates $1$-budget EJR+ up to any $k$ projects. For the set $Q$ of the $k$ cheap projects,
--   $$
--   0+c(Q)=\tfrac12\not> 1=\frac{|N'|\,B}{n}.
--   $$
--
--   The case $k=1$ is the separation of EJR1 from EJR+.
--
--   **Formalization Note** EJR$k$ is `EJRk` from `Def_MixedPB_EJRVariants` and EJR+$k$ is `EJRPlusK` from `Def_MixedPB_EJRPlusK`. The projects are `Fin (k+1)`, the expensive one being `Fin.last k`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Proposition 4 (EJR+ up to any k projects implies EJR up to k projects), Definitions 8 and 15. Strictness complement to MixedPB.proposition_4_ejr_plus_k_implies_ejr_k.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem proposition_4_converse_fails (k : ℕ) (hk : 1 ≤ k) :
    ∃ (I : Instance 1 (Fin (k + 1))) (Pstar : Finset (Fin (k + 1))),
      EJRk I 1 k Pstar ∧ ¬ EJRPlusK I 1 k Pstar := by sorry

end MixedPB
