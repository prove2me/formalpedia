-- Prove2me | Theorems.hex_7b.hex_87.Thm_MixedPB_greedy_cc_not_alpha_efficient
-- name    : MixedPB.greedy_cc_not_alpha_efficient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:59:34.553956+00:00
-- url     : https://prove2.me/theorems/7b874fe8-c2f2-5535-85d0-238e5da55cac
-- title:
--   GreedyCC is not $\alpha$-efficient up to one project for any $\alpha$
-- statement:
--   Greedy Chamberlin–Courant (GreedyCC) provides no efficiency guarantee: for every budget share $\alpha\in(0,1]$ there is an instance on which every GreedyCC outcome, using the full budget $B$, fails to be $\alpha$-efficient up to one project.
--
--   For every $\alpha\in(0,1]$ there is an instance on which GreedyCC has an outcome, with no pre-selected projects. Moreover, **every** such outcome $P^*$ is beaten in utilitarian welfare by some set $Q$ with $c(Q)\le\alpha B$, and so is every extension $P^*\cup\{p\}$ by a single project.
--
--   A witness has one voter, budget $B=1$, and three approved projects of costs $d/2$, $d$ and $d$, where $d=\alpha/3$. GreedyCC buys the cheapest project, which has the highest number of unrepresented supporters per unit cost. It then stops, because every voter is represented. Its welfare is $d/2$, and adding one project gives at most $3d/2$. The two projects of cost $d$ together cost $2d\le\alpha B$ and give welfare $2d$.
--
--   GreedyCC optimizes coverage rather than welfare or proportionality, as Appendix E notes. This result makes precise that it can leave almost the whole budget unused. That is why, in the mixed framework, it is combined with an efficient rule such as Greedy.
--
--   **Formalization Note** GreedyCC outcomes are given by `IsGreedyCCOutcome` from `Def_MixedPB_GreedyCC`, which allows any tie-breaking. $\alpha$-efficiency up to one project is `EfficientUpToOne I (α * B)` from `Def_MixedPB_Efficiency`, as in Proposition 2.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Greedy Chamberlin-Courant: 'its objective is neither efficiency nor proportionality') and Definition 2 / Proposition 2 (alpha-efficiency up to one project)

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_not_alpha_efficient (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsGreedyCCOutcome I I.budget ∅ Q) ∧
      ∀ Q, IsGreedyCCOutcome I I.budget ∅ Q → ¬ EfficientUpToOne I (α * I.budget) Q := by sorry

end MixedPB
