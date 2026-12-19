-- Prove2me | Theorems.hex_8d.hex_db.Thm_MixedPB_equal_split_greedy_half_ejr_k
-- name    : MixedPB.equal_split_greedy_half_ejr_k
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:39:04.032215+00:00
-- url     : https://prove2.me/theorems/8ddb9392-3c7b-5bb9-aedd-4ac4f5b72ef7
-- title:
--   Equal-Split after Greedy: $\frac12\alpha_E$- and $\frac12\alpha$-budget EJR up to $k$
-- statement:
--   **Equal-Split MES after Greedy satisfies half-budget EJR up to $k$ projects, for every $k\ge1$.**
--
--   Let $I$ be a participatory budgeting instance with $n$ voters and budget $B$, and let $k\ge1$. Suppose the following.
--
--   1. $P_0$ is an outcome of Greedy (standard or early-stopping) with budget $B_{\mathrm G}\ge0$, started from the empty set.
--   2. $\pi$ is the Equal-Split pre-allocation of $P_0$.
--   3. $B_{\mathrm{MES}}=c(P_0)+\alpha B\le B$.
--   4. $b$ is a pre-allocation profile for $(P_0,\alpha,\pi)$ (Definition 7).
--   5. $\alpha^{\text{Equal-Split}}$ is the minimum voter budget share (Definition 9).
--   6. $P^*$ is an outcome of MES with cost satisfaction, started from $P_0$ with budgets $b$.
--
--   Then $P^*$ satisfies both
--   $$
--   \tfrac12\alpha^{\text{Equal-Split}}\text{-budget EJR up to }k\text{ projects}\qquad\text{and}\qquad \tfrac12\alpha\text{-budget EJR up to }k\text{ projects}
--   $$
--   (Definition 15).
--
--   This is the positive side of a bracket. The companion theorem `MixedPB.equal_split_greedy_min_share_ejr_k_violation` shows that the factor $\tfrac12$ cannot be replaced by any $\theta\ge1-\frac1{(k+2)^2}$. The companion theorem `MixedPB.equal_split_greedy_first_violates_ejr_k` shows that the factor cannot be dropped at the available share $\alpha$. So for Equal-Split after Greedy, the best factor $\theta$ such that $\theta\alpha^{\text{Equal-Split}}$-budget EJR up to $k$ projects always holds lies in $\bigl[\tfrac12,\,1-\tfrac1{(k+2)^2}\bigr)$.
--
--   **Formalization Note** The proof combines four results: half-budget EJR+ up to one project for Equal-Split after Greedy, the implication from EJR+ up to $k$ to EJR up to $k$, monotonicity of EJR up to $k$ in $k$ and in the share, and Observation 2 ($\alpha\le\alpha^{\text{Equal-Split}}$).
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, arXiv:2606.23320v2 (2026): Theorem 3 (thm:equal_split_EJR, corrected factor 1/2), Proposition 4, Observation 2, Definitions 7, 9, 15, Figure 7

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB

theorem equal_split_greedy_half_ejr_k {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (B_MES α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hbudget : B_MES = costSet I pre + α * I.budget)
    (hBMES : B_MES ≤ I.budget)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (hk : 1 ≤ k) :
    EJRk I (αE * (1 / 2)) k Pstar ∧ EJRk I (α * (1 / 2)) k Pstar := by sorry

end MixedPB
