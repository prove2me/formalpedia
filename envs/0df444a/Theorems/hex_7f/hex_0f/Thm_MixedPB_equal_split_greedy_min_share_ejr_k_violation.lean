-- Prove2me | Theorems.hex_7f.hex_0f.Thm_MixedPB_equal_split_greedy_min_share_ejr_k_violation
-- name    : MixedPB.equal_split_greedy_min_share_ejr_k_violation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:34:18.712292+00:00
-- url     : https://prove2.me/theorems/7f0f8657-00eb-525c-bc69-e4e78eba5bab
-- title:
--   Equal-Split after Greedy violates $\theta\alpha_E$-budget EJR up to $k$ ($\theta \ge 1-1/(k+2)^2$)
-- statement:
--   **Equal-Split MES after standard Greedy can violate $\theta\alpha^{\text{Equal-Split}}$-budget EJR up to $k$ projects, for $\theta\ge 1-\frac1{(k+2)^2}$.**
--
--   Fix an integer $k\ge1$ and a real number $\theta$ with
--   $$
--   \theta\ \ge\ 1-\frac{1}{(k+2)^2}.
--   $$
--   There is a participatory budgeting instance $I$ with $n$ voters and total budget $B$, a Greedy budget $B_{\mathrm G}>0$, and sets of projects $P_0$ and $P^*$, with the following properties.
--
--   1. $P_0$ is an outcome of standard Greedy with budget $B_{\mathrm G}$, started from the empty set.
--   2. $\pi$ is the Equal-Split pre-allocation of $P_0$ (Method 3).
--   3. $b$ is a pre-allocation profile for $(P_0,\alpha,\pi)$ (Definition 7) for some available budget share $\alpha$.
--   4. $\alpha^{\text{Equal-Split}}$ is the resulting minimum voter budget share (Definition 9), namely
--   $$
--   \alpha^{\text{Equal-Split}}=\frac{n}{B}\,\min_i(\pi_i+b_i).
--   $$
--   5. $P^*$ is an outcome of MES with cost satisfaction, started from $P_0$ with budgets $b$.
--   6. $P^*$ does **not** satisfy $\theta\alpha^{\text{Equal-Split}}$-budget EJR up to $k$ projects (Definition 15).
--
--   In particular, taking $\theta=1$: the minimum voter budget share does not guarantee EJR up to $k$ projects for Equal-Split after Greedy, for any $k\ge1$. Proposition 4 of the source shows that EJR+ up to any $k$ projects implies EJR up to $k$ projects. Hence, for $k=2$, the same outcome also violates the $\alpha^{\text{Equal-Split}}$-budget EJR+ up to any two projects that Theorem 3 of the source asserts for this mixed rule. Positive results with the smaller factor $\frac{k+1}{|N'|+1}$ remain consistent with this example, since here $|N'|=k+2$.
--
--   **Formalization Note** The witness is the instance of `MixedPB.equal_split_greedy_first_violates_ejr_k`. Every voter ends with endowment $\pi_i+b_i=L=k(k+1)(k+2)$, so $\alpha^{\text{Equal-Split}}B/n=L$. The group of size $k+2$ is cohesive for the $k^2+3k$ small projects exactly when $\theta\ge(k+1)(k+3)/(k+2)^2$. Greedy and MES are stated with arbitrary tie-breaking; the runs used break ties in favor of large projects.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, arXiv:2606.23320v2 (2026): Theorem 3 (thm:equal_split_EJR), Proposition 4, Definitions 7, 9, 15; Method 3

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB

theorem equal_split_greedy_min_share_ejr_k_violation (k : ℕ) (hk : 1 ≤ k) (θ : ℝ)
    (hθ : 1 - 1 / ((k : ℝ) + 2) ^ 2 ≤ θ) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (B_G α αE : ℝ)
      (P₀ Pstar : Finset (Fin m)) (π b : Fin n → ℝ),
      0 < B_G ∧ IsGreedyOutcome I .standard B_G ∅ P₀ ∧
      IsEqualSplitPayment I P₀ π ∧ IsPreallocationProfile I P₀ α π b ∧
      IsMinimumVoterBudgetShare I π b αE ∧
      IsCostMESOutcome I P₀ b Pstar ∧ ¬ EJRk I (θ * αE) k Pstar := by sorry

end MixedPB
