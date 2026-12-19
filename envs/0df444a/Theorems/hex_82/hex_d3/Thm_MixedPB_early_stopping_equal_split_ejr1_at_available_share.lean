-- Prove2me | Theorems.hex_82.hex_d3.Thm_MixedPB_early_stopping_equal_split_ejr1_at_available_share
-- name    : MixedPB.early_stopping_equal_split_ejr1_at_available_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:22:50.833811+00:00
-- url     : https://prove2.me/theorems/82d3bab3-a64b-5fb6-8b09-ce32b3b892c0
-- title:
--   Greedy (early stopping) + MES Equal-Split: $\alpha$-budget EJR+ and EJR1
-- statement:
--   Run a mixed rule from the empty initial set. Its first rule is **Greedy with early stopping** (budget $B_G$, output $P_0$); its second is MES with cost satisfaction (budget $B_{MES}$, Equal-Split payments $\pi$ for $P_0$, and rebalanced budgets $b$ at the available share); arbitrary later rules may follow. Let
--
--   $$\alpha=\frac{B_{MES}-c(P_0)}{B}$$
--
--   be the available share. Then the final outcome $P^*$ satisfies
--
--   1. $\alpha$-budget EJR+ up to any project, and hence
--   2. $\alpha$-budget EJR up to one project (EJR1).
--
--   This marks the boundary of Proposition 8: there, Equal-Split pre-allocation after (standard) Greedy violates $\alpha$-budget EJR1. With early stopping, every pre-selected project has at least as much support as every unselected one, and the violation disappears. It also confirms the marker "$^\ddagger$" in Table 2 of the source (proportionality guarantees and violations): the arbitrarily weak EJR-up-to-$k$ violation of Equal-Split does not survive a Greedy pre-selection, at least not with early stopping.
--
--   **Formalization Note.** $\alpha$ is written out as `(B_MES - costSet I pre) / I.budget`; $\alpha_E$, the Equal-Split minimum voter budget share, appears only as a hypothesis.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, arXiv 2606.23320v2: Theorem 3 (p. 12), Proposition 8 and Table 2 (Appendix B), Observation 2 (p. 10), Section 3 (Greedy with early stopping, p. 6)

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

theorem early_stopping_equal_split_ejr1_at_available_share
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (GreedyR MESR : VotingRule n P)
    (later : List (VotingRule n P)) (B_G B_MES : ℝ) (laterBudgets : List ℝ)
    (pre mesOut final : Finset P) (π b : Fin n → ℝ) (αE : ℝ)
    (hmix : IsMixedExecution I (GreedyR :: MESR :: later)
      (B_G :: B_MES :: laterBudgets) ∅ final)
    (hgreedyRule : GreedyR I B_G ∅ = pre)
    (hgreedy : IsGreedyOutcome I .earlyStopping B_G ∅ pre)
    (hmesRule : MESR I B_MES pre = mesOut)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre
      ((B_MES - costSet I pre) / I.budget) π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    EJRPlus I ((B_MES - costSet I pre) / I.budget) final ∧
      EJR1 I ((B_MES - costSet I pre) / I.budget) final := by sorry

end MixedPB
