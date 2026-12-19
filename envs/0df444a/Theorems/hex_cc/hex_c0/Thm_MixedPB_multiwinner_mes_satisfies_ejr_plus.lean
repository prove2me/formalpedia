-- Prove2me | Theorems.hex_cc.hex_c0.Thm_MixedPB_multiwinner_mes_satisfies_ejr_plus
-- name    : MixedPB.multiwinner_mes_satisfies_ejr_plus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:30:24.089044+00:00
-- url     : https://prove2.me/theorems/ccc0516a-3648-5640-bac3-7e5c47c3d8cb
-- title:
--   MES satisfies multiwinner EJR+
-- statement:
--   In approval-based multiwinner elections, MES satisfies the multiwinner version of EJR+ (Definition 10).
--
--   Let $I$ be a multiwinner instance: every project costs $1$ and the budget $B$ is an integer. Let $\alpha\ge0$, and let $P^*$ be the outcome of any terminal MES run (cost satisfaction, any tie-breaking) from no pre-selected projects, with every voter holding $\alpha B/n$. Then for every nonempty group $N'$ and every project $p\notin P^*$ approved by all of $N'$, some voter $i\in N'$ satisfies
--   $$
--   |A_i\cap P^*|\ \ge\ \Big\lfloor \alpha\frac{|N'|\,B}{n}\Big\rfloor .
--   $$
--
--   This is the statement in Section 7.1 that "MES always selects an outcome satisfying EJR+" for multiwinner instances, in the $\alpha$-budget form used for mixed rules.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Section 7.1 (Multiwinner Voting): 'MES always selects an outcome satisfying EJR+', Definition 10; arXiv 2606.23320v2

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_b7.hex_c3.Def_MixedPB_Multiwinner

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem multiwinner_mes_satisfies_ejr_plus {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hI : IsMultiwinnerInstance I) (α : ℝ) (hα : 0 ≤ α)
    (Pstar : Finset P)
    (h : IsCostMESOutcome I ∅ (fun _ => α * I.budget / n) Pstar) :
    MultiwinnerEJRPlus I α Pstar := by sorry

end MixedPB
