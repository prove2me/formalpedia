-- Prove2me | Theorems.hex_bc.hex_66.Thm_MixedPB_strongEJRPlus_cost_implies_ejrPlus
-- name    : MixedPB.strongEJRPlus_cost_implies_ejrPlus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:38:24.558547+00:00
-- url     : https://prove2.me/theorems/bc665d4f-4917-5ba1-b6bd-7ab3543f534f
-- title:
--   Strong EJR+ implies EJR+ under cost satisfaction
-- statement:
--   **Strong EJR+ implies EJR+ under cost satisfaction.**
--
--   Let $P^*$ be an outcome and $\alpha\ge0$. Take satisfaction equal to cost, $\mu(p)=c(p)$. Suppose $P^*$ satisfies $\alpha$-budget Strong EJR+ up to any project (Definition 11). That is, for every project $p\notin P^*$ and every group $N'$ containing a supporter of $p$, some $i\in N'$ has
--   $$\frac{\alpha B}{n}<\sum_{q\in(P^*\cup\{p\})\cap A_i}c(q)\,\min\Big\{\frac{1}{|N'\cap N_q|},\frac{1}{|N'\cap N_p|}\Big\}.$$
--   Then $P^*$ satisfies $\alpha$-budget EJR+ (Definition 3). That is, for every nonempty $N'$ and every commonly approved $p\notin P^*$, some $i\in N'$ has
--   $$\alpha\,\frac{|N'|\,B}{n}<c(A_i\cap P^*)+c(p).$$
--
--   This is the reason the Strong EJR+ guarantee of Theorem 5 yields the EJR+ guarantee of Theorem 2 for the Value-Based method with cost satisfaction.
-- source:
--   arXiv:2606.23320v2, Definitions 3 and 11; Section 7 (Strong EJR+ generalizes EJR+ under cost satisfaction)

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

set_option autoImplicit false

namespace MixedPB

/-- Under cost satisfaction, `α`-budget Strong EJR+ up to any project implies `α`-budget EJR+. -/
theorem strongEJRPlus_cost_implies_ejrPlus {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (Pstar : Finset P)
    (h : StrongEJRPlus I ⟨I.cost, I.cost_pos⟩ α Pstar) : EJRPlus I α Pstar := by sorry

end MixedPB
