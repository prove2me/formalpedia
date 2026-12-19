-- Prove2me | Theorems.hex_bd.hex_13.Thm_MixedPB_theorem_1_null_ejr_k
-- name    : MixedPB.theorem_1_null_ejr_k
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:15:00.30257+00:00
-- url     : https://prove2.me/theorems/bd137eb4-c321-5dde-96f6-dba0bd24fadd
-- title:
--   Null MES satisfies $\alpha$-budget EJR+X$k$ and EJR$k$ for all $k\ge 1$
-- statement:
--   This is the full chain of guarantees for the Null pre-allocation method recorded in Table 2 and Figure 7.
--
--   Let $I$ be a participatory-budgeting instance with cost satisfaction. Consider a mixed voting rule whose MES stage receives:
--
--   - pre-selected projects $P_0$;
--   - MES budget $B_{MES}$ and available share $\alpha=(B_{MES}-c(P_0))/B$;
--   - Null payments $\pi\equiv0$;
--   - the rebalanced MES budgets $b$ (Definition 7).
--
--   Then for every $k\ge1$, the final outcome $P^*$ satisfies both:
--
--   1. $\alpha$-budget EJR+ up to any $k$ projects (Definition 8);
--   2. $\alpha$-budget EJR$k$ (Definition 15).
--
--   Theorem 1 is the case $k=1$ of (1). For Null payments the minimum voter budget share equals $\alpha$, so this is the $\alpha^{\mathrm{Null}}$-budget guarantee of Table 2, carried down the hierarchy of Figure 7.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 1 (PDF p. 10), Table 2 and Figure 7 (Appendix B), Definitions 8 and 15

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_1_null_ejr_k
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α : ℝ)
    (pre mesOut : Finset P) (π b : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hnull : IsNullPayment π)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    ∀ k : ℕ, 1 ≤ k → EJRPlusK I α k final ∧ EJRk I α k final := by sorry

end MixedPB
