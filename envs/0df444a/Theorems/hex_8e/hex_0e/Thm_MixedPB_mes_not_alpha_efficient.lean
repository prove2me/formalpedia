-- Prove2me | Theorems.hex_8e.hex_0e.Thm_MixedPB_mes_not_alpha_efficient
-- name    : MixedPB.mes_not_alpha_efficient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:17:02.145068+00:00
-- url     : https://prove2.me/theorems/8e0ebf07-6d6b-528d-9739-18b805daa18a
-- title:
--   MES is not α-efficient for any α
-- statement:
--   The Method of Equal Shares (MES) with cost satisfaction is not $\alpha$-efficient (Definition 2) for any $\alpha\in(0,1]$. By contrast, Proposition 2 shows that Greedy is $\alpha$-efficient.
--
--   For every $\alpha$ with $0<\alpha\le1$, there is an instance $I=(B,P,A,c)$ with the following properties.
--   1. MES with cost satisfaction, started from $P_0=\emptyset$ with equal budgets $B/n$, has at least one outcome.
--   2. No MES outcome $Q$ is efficient up to one project with respect to the reduced budget $\alpha B$. That is, $Q$ is not welfare-optimal among the outcomes of cost at most $\alpha B$, and adding any single project $p\notin Q$ does not make it welfare-optimal either.
--
--   Here welfare is utilitarian welfare under cost satisfaction, $W(S)=\sum_{i\in N}c(S\cap A_i)$. Thus MES can lose welfare by an unbounded factor, even against a competitor restricted to an arbitrarily small fraction of the budget. This complements the analogous results for BOS, Sequential Phragmén, and Greedy-CC, and it is the reason the paper mixes MES with Greedy.
--
--   **Formalization Note** The witness has $k+1$ voters with $k=\lceil 4/\alpha\rceil$, budget $k+1$ (so each voter's equal share is $1$), and two projects of cost $2$. Both projects are approved by voter $0$ only, and the remaining voters approve nothing. "Efficient up to one" is `EfficientUpToOne I (α * I.budget) Q`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 3, Definition 2 (efficiency up to one project) and Proposition 2 (contrast with Greedy); MES as in Section 2.

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem mes_not_alpha_efficient (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsCostMESOutcome I ∅ (fun _ => I.budget / n) Q) ∧
      ∀ Q, IsCostMESOutcome I ∅ (fun _ => I.budget / n) Q →
        ¬ EfficientUpToOne I (α * I.budget) Q := by sorry

end MixedPB
