-- Prove2me | Theorems.hex_57.hex_0c.Thm_MixedPB_seq_phragmen_adapted_time_exists_unique
-- name    : MixedPB.seq_phragmen_adapted_time_exists_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:46:36.702986+00:00
-- url     : https://prove2.me/theorems/570c573a-ce23-5ee9-91f4-a955aa60fc9f
-- title:
--   Adapted SeqPhragmén: unique affordability time
-- statement:
--   The affordability time in the **adapted Sequential Phragmén** rule (Appendix E) is well defined.
--
--   Let $I$ be a participatory budgeting instance and let $p$ be a project with (nonempty) supporter set $N_p$ and cost $c(p)>0$. Let $\ell_i\in\mathbb R$ be the initial load of voter $i$, which in the mixed-rule adaptation comes from the first step of a pre-allocation method. At time $t$ every voter has budget $b_i=t$. In the adapted rule, a voter contributes $\max(0,b_i-\ell_i)$, so that a voter who already spent $\ell_i$ on pre-selected projects "will not increase until time $t=\ell_i$". Then there is exactly one $t\in\mathbb R$ with
--
--   $$
--   \sum_{i\in N_p}\max\bigl(0,\;t-\ell_i\bigr)=c(p).
--   $$
--
--   In particular, the minimum time $t$ at which $p$ becomes affordable by its supporters, which SeqPhragmén looks for in each iteration, exists. It is the unique solution of this equation, so the adapted affordability condition always determines a well-defined candidate time for every project.
--
--   **Formalization Note** The time-$t$ budgets $b_i=t$ are substituted directly. No sign condition on the loads is needed. The nonempty-support and positive-cost assumptions are fields of `Instance`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix E, PDF p. 32 (Sequential Phragmén adaptation: minimum t with sum over N_p of max(0, b_i - l_i) = c(p))

import Definitions.hex_83.hex_31.Def_MixedPB_Instance
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

namespace MixedPB

theorem seq_phragmen_adapted_time_exists_unique {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) :
    ∃! t : ℝ, ∑ i ∈ supporters I p, max 0 (t - ℓ i) = I.cost p := by sorry

end MixedPB
