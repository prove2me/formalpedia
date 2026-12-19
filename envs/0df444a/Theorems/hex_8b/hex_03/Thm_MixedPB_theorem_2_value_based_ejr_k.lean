-- Prove2me | Theorems.hex_8b.hex_03.Thm_MixedPB_theorem_2_value_based_ejr_k
-- name    : MixedPB.theorem_2_value_based_ejr_k
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:13:04.647875+00:00
-- url     : https://prove2.me/theorems/8b03c8e3-291c-5cf6-b679-b50fa1cde045
-- title:
--   Value-Based MES satisfies $\alpha^{VB}$-budget EJR+X$k$ and EJR$k$ for all $k\ge 1$
-- statement:
--   This is the full chain of guarantees for the Value-Based pre-allocation method recorded in Table 2 and Figure 7.
--
--   Let $I$ be a participatory-budgeting instance with cost satisfaction. Consider a mixed voting rule whose MES stage receives:
--
--   - pre-selected projects $P_0$;
--   - MES budget $B_{MES}$ and available share $\alpha$;
--   - Value-Based payments $\pi$ with threshold value $v^*$;
--   - the rebalanced MES budgets $b$ (Definition 7).
--
--   Let $\alpha^{\mathrm{VB}}$ be the resulting minimum voter budget share (Definition 9). Then for every $k\ge1$, the final outcome $P^*$ satisfies both:
--
--   1. $\alpha^{\mathrm{VB}}$-budget EJR+ up to any $k$ projects (Definition 8);
--   2. $\alpha^{\mathrm{VB}}$-budget EJR$k$ (Definition 15).
--
--   Theorem 2 gives the case $k=1$ of (1). The statement shows that the arrows of Figure 7 transfer this guarantee down the whole hierarchy of weaker axioms. The hypothesis $\alpha\le\alpha^{\mathrm{VB}}$ is not needed, because it always holds (Observation 2).
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 2 (PDF p. 11), Table 2 and Figure 7 (Appendix B), Definitions 8, 9, 15

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_2_value_based_ejr_k
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αV vstar : ℝ)
    (pre mesOut : Finset P) (π b : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hvalue : IsValueBasedPayment I I.cost B_MES pre π vstar)
    (hmin : IsMinimumVoterBudgetShare I π b αV)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    ∀ k : ℕ, 1 ≤ k → EJRPlusK I αV k final ∧ EJRk I αV k final := by sorry

end MixedPB
