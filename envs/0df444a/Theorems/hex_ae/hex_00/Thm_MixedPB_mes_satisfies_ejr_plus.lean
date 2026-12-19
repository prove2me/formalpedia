-- Prove2me | Theorems.hex_ae.hex_00.Thm_MixedPB_mes_satisfies_ejr_plus
-- name    : MixedPB.mes_satisfies_ejr_plus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:25:14.243483+00:00
-- url     : https://prove2.me/theorems/ae004f2b-87ad-53f2-84dd-8b1bacb22e1e
-- title:
--   MES satisfies EJR+ up to any project
-- statement:
--   **MES satisfies EJR+ up to any project.**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$, budget $B>0$, project costs $c(p)>0$, and approval sets $A_i$. Let $\alpha\ge0$. Run the Method of Equal Shares with cost satisfaction from the empty set, giving every voter the budget $\alpha B/n$, until termination (with arbitrary tie-breaking), and let $P^*$ be the outcome.
--
--   Then $P^*$ satisfies $\alpha$-budget EJR+ up to any project. For every nonempty group $N'\subseteq N$ and every project $p\notin P^*$ approved by all members of $N'$, some voter $i\in N'$ has
--
--   $$
--   c(A_i\cap P^*)+c(p)\ >\ \alpha\,\frac{|N'|\,B}{n}.
--   $$
--
--   With $\alpha=1$, this is the known guarantee of MES (Brill and Peters 2023), on which the paper's Theorem 1 builds ("MES-Null meets — but does not exceed — our theoretical baseline").
--
--   **Formalization Note** Uses `EJRPlus` (nonempty-group reading) and `IsCostMESOutcome` from the platform definitions. The proof is a direct corollary of [mes_ejr_plus_core](p2m:theorem/23668daf-a0ef-5b23-ba1b-e7e1dcba960f).
-- source:
--   arXiv:2606.23320v2, Section 4 (discussion of Theorem 1: MES-Null meets the baseline; Proposition 19 of Brill and Peters 2023); Definition 3

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

/-- MES satisfies EJR+ up to any project: every terminal outcome of MES with cost satisfaction,
run from scratch with equal budgets `α B / n` (`α ≥ 0`), satisfies `α`-budget EJR+ up to any
project (Definition 3 at budget `α B`). -/
theorem mes_satisfies_ejr_plus {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) (Pstar : Finset P)
    (h : IsCostMESOutcome I ∅ (fun _ => α * I.budget / n) Pstar) :
    EJRPlus I α Pstar := by sorry

end MixedPB
