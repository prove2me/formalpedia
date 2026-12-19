-- Prove2me | Theorems.hex_a3.hex_12.Thm_MixedPB_early_stopping_greedy_selected_support_dominates
-- name    : MixedPB.early_stopping_greedy_selected_support_dominates
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:55:28.52308+00:00
-- url     : https://prove2.me/theorems/a312af74-bd09-52ae-9513-e9dcfee13c73
-- title:
--   Early-stopping Greedy picks dominate rejected projects in support
-- statement:
--   Greedy with early stopping selects projects in order of support: every project it adds has at least as many supporters as every project it leaves out.
--
--   Let $I$ be a participatory budgeting instance, $B$ a budget and $P_0$ a pre-selected set. If $E$ is a possible outcome of Greedy with early stopping started at $P_0$ with budget $B$, then $P_0 \subseteq E$ and
--   $$
--   |N_q| \le |N_p| \qquad \text{for every } p \in E \setminus P_0 \text{ and every } q \notin E,
--   $$
--   where $N_p$ is the set of voters approving $p$.
--
--   The paper's proof of Theorem 3 (Appendix A.2) uses exactly this property of the Greedy stage: every pre-selected project has at least as many supporters as every unselected one. It is what bounds the Equal-Split payment $c(p)/|N_p|$ of a pre-selected project by the per-supporter cost of an unselected project. Standard Greedy does not have this property. After skipping an unaffordable, well-supported project it may add a less supported one, which is why the corrected Theorem 3 assumes early stopping.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Greedy with early stopping (Section 3, PDF p. 6) and the proof of Theorem 3 (Appendix A.2)

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

theorem early_stopping_greedy_selected_support_dominates {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (P₀ E : Finset P)
    (h : IsGreedyOutcome I .earlyStopping B P₀ E) :
    P₀ ⊆ E ∧ ∀ p ∈ E \ P₀, ∀ q, q ∉ E → (supporters I q).card ≤ (supporters I p).card := by sorry

end MixedPB
