-- Prove2me | Theorems.hex_89.hex_74.Thm_MixedPB_theorem_3_strong_ejr_plus_group_factor_upper_bound
-- name    : MixedPB.theorem_3_strong_ejr_plus_group_factor_upper_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:25:22.511308+00:00
-- url     : https://prove2.me/theorems/8974753e-40ab-5541-ba30-c7ef6f90daef
-- title:
--   Theorem 3 with standard Greedy: group-support Strong EJR+ factor is at most $\frac{m+1}{2m}$
-- statement:
--   **The group-support Strong EJR+ factor for Greedy + Equal-Split + MES is at most $\frac{m+1}{2m}$.**
--
--   Fix an integer $m\ge1$ and a factor $\theta>\frac{m+1}{2m}$. Consider the following guarantee, for Greedy (either variant) followed by MES with Equal-Split pre-allocation, minimum voter budget share $\alpha_E$, and outcome $P^*$:
--
--   > for every project $p\notin P^*$ and every group $N'$ with $1\le|N'\cap N_p|\le m$, some $i\in N'$ satisfies
--   > $$\sum_{q\in(P^*\cup\{p\})\cap A_i}\frac{c(q)}{\max\{|N'\cap N_q|,|N'\cap N_p|\}}>\theta\,\alpha_E\,\frac{B}{n}.$$
--
--   This guarantee does **not** hold for all instances.
--
--   Combined with the [lower bound](p2m:theorem/0a676908-33af-58f3-8f9c-df6f00d27ce3), the optimal factor for groups of support $m$ lies in
--   $$
--   \Bigl[\frac{m}{2m-1},\;\frac{m+1}{2m}\Bigr].
--   $$
--   The two bounds coincide at $m=1$ (factor $1$), and both tend to $\tfrac12$.
--
--   **Formalization Note** The statement negates the universal claim, quantified over all instances, both Greedy variants, Equal-Split payments, rebalanced profiles, minimum shares, MES outcomes, projects $p\notin P^*$ and groups with `(N' ∩ supporters I p).card ≤ m`. The weights are `strongEJRTerm I ⟨I.cost, I.cost_pos⟩ N' p q`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation), Definitions 7-9 and 11 (Strong EJR+ up to any project); upper bound for the group-support refinement.

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_strong_ejr_plus_group_factor_upper_bound (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (hθ : ((m : ℝ) + 1) / (2 * m) < θ) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar)
      (p : P) (hp : p ∉ Pstar) (N' : Finset (Fin n))
      (hne : (N' ∩ supporters I p).Nonempty) (hcard : (N' ∩ supporters I p).card ≤ m),
      ∃ i ∈ N', αE * θ * I.budget / (n : ℝ) <
        ∑ q ∈ (insert p Pstar) ∩ I.approvals i, strongEJRTerm I ⟨I.cost, I.cost_pos⟩ N' p q) := by sorry

end MixedPB
