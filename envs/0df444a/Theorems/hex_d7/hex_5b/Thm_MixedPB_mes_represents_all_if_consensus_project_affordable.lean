-- Prove2me | Theorems.hex_d7.hex_5b.Thm_MixedPB_mes_represents_all_if_consensus_project_affordable
-- name    : MixedPB.mes_represents_all_if_consensus_project_affordable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:39:07.637962+00:00
-- url     : https://prove2.me/theorems/d75b80f9-5202-5bb2-b440-cef0ce0babf3
-- title:
--   MES represents everyone when a consensus project fits
-- statement:
--   If some project is approved by every voter and fits into the budget, then every outcome of MES (with cost satisfaction and equal budgets) represents every voter.
--
--   Let $I=(B,P,A,c)$ be an instance with $n$ voters, and let $y$ be a project with $N_y=N$ and $c(y)\le B$. Let $Q$ be any outcome of MES with cost satisfaction, started from $\emptyset$ with equal budgets $B/n$. Then
--   $$
--   A_i\cap Q\neq\emptyset\qquad\text{for every voter }i.
--   $$
--
--   This is a positive counterpart to the representation failures of Sequential Phragmén, Greedy-CC, and Value-Greedy with $\mu\equiv1$, each of which can represent a single voter on such an instance. MES prices projects by the per-unit payment $\rho$, which equals $1/|N_p|$ when equal shares are payable. A consensus project therefore attains the smallest possible price $1/n$, and only projects approved by all voters attain it. So MES's first purchase is approved by everyone, for every tie-breaking.
--
--   **Formalization Note** The consensus hypothesis is `supporters I y = Finset.univ`, and the outcome is `IsCostMESOutcome I ∅ (fun _ => I.budget / n) Q`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (MES) and Definition 16 (fraction of represented voters).

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem mes_represents_all_if_consensus_project_affordable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (y : P) (hy : supporters I y = Finset.univ) (hcost : I.cost y ≤ I.budget)
    (Q : Finset P) (hQ : IsCostMESOutcome I ∅ (fun _ => I.budget / n) Q) :
    ∀ i, (I.approvals i ∩ Q).Nonempty := by sorry

end MixedPB
