-- Prove2me | Theorems.hex_78.hex_8f.Thm_MixedPB_ejr1_does_not_imply_ejr_plus
-- name    : MixedPB.ejr1_does_not_imply_ejr_plus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:29:36.810485+00:00
-- url     : https://prove2.me/theorems/788f743d-ade6-52fe-87ae-77398881fefb
-- title:
--   EJR up to one project does not imply EJR+
-- statement:
--   $\alpha$-budget EJR+ up to any project is strictly stronger than $\alpha$-budget EJR up to one project (EJR1, Definition 14). The separating outcome also violates $\alpha$-budget EJR (Definition 13).
--
--   Consider a single voter ($n=1$) with budget $B=1$ who approves two projects, $a$ with $c(a)=\tfrac12$ and $b$ with $c(b)=2$, and the empty outcome $P^*=\emptyset$. For every $\alpha$ with
--   $$
--   \tfrac12\le\alpha<2,
--   $$
--   1. $P^*$ satisfies $\alpha$-budget EJR1,
--   2. $P^*$ violates $\alpha$-budget EJR+ up to any project, and
--   3. $P^*$ violates $\alpha$-budget EJR.
--
--   EJR1 is satisfied because of the expensive approved project $b$. It is not part of any cohesive set (its cost exceeds $\alpha B$), but it can still serve as the "one more project" that EJR1 allows. EJR+ instead asks about the cheap project $a$ itself, which the voter could afford alone.
--
--   Together with the implication EJR+ $\Rightarrow$ EJR1 (Appendix B), this shows the implication is strict.
--
--   **Formalization Note** EJR1 and EJR are `EJR1` and `EJR` from `Def_MixedPB_EJRVariants`, and EJR+ is `EJRPlus`. The instance is an explicit `Instance 1 (Fin 2)`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix B (Proportionality Violations), Definitions 13 (EJR) and 14 (EJR1); Definition 3 (EJR+ up to any project). Strictness complement to MixedPB.ejr_plus_implies_ejr1.

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem ejr1_does_not_imply_ejr_plus :
    ∃ (I : Instance 1 (Fin 2)) (Pstar : Finset (Fin 2)),
      ∀ α : ℝ, 1 / 2 ≤ α → α < 2 →
        EJR1 I α Pstar ∧ ¬ EJRPlus I α Pstar ∧ ¬ EJR I α Pstar := by sorry

end MixedPB
