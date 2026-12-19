-- Prove2me | Theorems.hex_70.hex_77.Thm_MixedPB_ejr_plus_does_not_imply_ejr
-- name    : MixedPB.ejr_plus_does_not_imply_ejr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:31:36.174496+00:00
-- url     : https://prove2.me/theorems/707728dc-2991-52cc-bee1-87f926a934e7
-- title:
--   EJR+ up to any project does not imply EJR
-- statement:
--   $\alpha$-budget EJR+ up to any project (Definition 3) does not imply $\alpha$-budget EJR (Definition 13), even for a single voter and a feasible outcome.
--
--   Consider one voter ($n=1$) with budget $B=2$ who approves three projects: $a$ and $b$ with $c(a)=c(b)=1$, and $y$ with $c(y)=\tfrac12$. Let $P^*=\{a,y\}$; it is feasible since $c(P^*)=\tfrac32\le B$. For every $\alpha$ with
--   $$
--   1\le\alpha<\tfrac54,
--   $$
--   the outcome $P^*$ satisfies $\alpha$-budget EJR+ up to any project but violates $\alpha$-budget EJR.
--
--   The voter's satisfaction is $\tfrac32$. For EJR+, the only unselected project is $b$, and
--   $$
--   \alpha B<\tfrac52=c(A_1\cap P^*)+c(b).
--   $$
--   For EJR, the pair $(\{1\},\{a,b\})$ is $\alpha$-cohesive because $c(\{a,b\})=2\le\alpha B$. However, $\{a,b\}\not\subseteq P^*$, and the voter's satisfaction $\tfrac32$ is below $c(\{a,b\})=2$.
--
--   EJR+ grants each group one more project on top of its current satisfaction. EJR instead requires full coverage of the cost of any cohesive set, so a satisfaction just short of $c(T)$ already violates EJR.
--
--   **Formalization Note** EJR is `EJR` from `Def_MixedPB_EJRVariants` (Definition 13) and EJR+ is `EJRPlus`. The instance is an explicit `Instance 1 (Fin 3)`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definition 3 (EJR+ up to any project) and Appendix B, Definition 13 (EJR).

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem ejr_plus_does_not_imply_ejr :
    ∃ (I : Instance 1 (Fin 3)) (Pstar : Finset (Fin 3)),
      costSet I Pstar ≤ I.budget ∧
      ∀ α : ℝ, 1 ≤ α → α < 5 / 4 → EJRPlus I α Pstar ∧ ¬ EJR I α Pstar := by sorry

end MixedPB
