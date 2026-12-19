-- Prove2me | Theorems.hex_cb.hex_8d.Thm_MixedPB_greedy_low_support_picks_cost_lt_rejected
-- name    : MixedPB.greedy_low_support_picks_cost_lt_rejected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:21:18.399144+00:00
-- url     : https://prove2.me/theorems/cb8d0036-2fbd-5b07-943a-ac264cb04f79
-- title:
--   Greedy's low-support picks cost less than any rejected project
-- statement:
--   **Greedy's low-support picks cost less than any rejected project.**
--
--   Fix a PB instance with costs $c(q)>0$ and supporter sets $N_q$, and a Greedy budget $B_G$. Run Greedy (standard or with early stopping, any tie-breaking) from a starting set $S_0$ with $c(S_0)\le B_G$, and let $T$ be its outcome. For every project $p\notin T$,
--
--   $$
--   c\bigl(\{q\in T\setminus S_0 : |N_q|<|N_p|\}\bigr) < c(p).
--   $$
--
--   In words: the projects Greedy added that have fewer supporters than a rejected project $p$ cost less, in total, than $p$ itself.
--
--   - **Standard Greedy.** These projects are all added after Greedy found $p$ unaffordable.
--   - **Early stopping.** The set is empty.
--
--   This is the quantitative form of the first step in the proof of Theorem 3: there is $P_0'\subseteq P_0$ with $|N_{p'}|\ge|N_p|$ for all $p'\in P_0'$ and $c(P_0')+c(p)>B_G$. It bounds how much a group of supporters of $p$ can be charged, by Equal-Split pre-allocation, for projects with fewer supporters than $p$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, proof of Theorem 3 (Appendix A, first step: P_0' with c(P_0')+c(p) > B_1); Greedy definition Section 3

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem greedy_low_support_picks_cost_lt_rejected {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (S₀ T : Finset P)
    (h : IsGreedyOutcome I v B_G S₀ T) (h0 : costSet I S₀ ≤ B_G) (p : P) (hp : p ∉ T) :
    costSet I ((T \ S₀).filter fun q => (supporters I q).card < (supporters I p).card) <
      I.cost p := by sorry

end MixedPB
