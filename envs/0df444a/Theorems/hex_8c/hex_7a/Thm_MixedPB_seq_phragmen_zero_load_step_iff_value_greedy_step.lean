-- Prove2me | Theorems.hex_8c.hex_7a.Thm_MixedPB_seq_phragmen_zero_load_step_iff_value_greedy_step
-- name    : MixedPB.seq_phragmen_zero_load_step_iff_value_greedy_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:12:01.949373+00:00
-- url     : https://prove2.me/theorems/8c7a2831-569b-5aaa-9e97-1b6c8cc0538c
-- title:
--   From zero loads, Sequential Phragmén steps are Value-Greedy steps
-- statement:
--   When all voter loads are zero, a step of (adapted) Sequential Phragmén is the same as a step of Greedy for approval satisfaction, ranked by value for money.
--
--   Let $I$ be an instance, let $B$ be a budget, let $S$ be the set of already-selected projects, and suppose every voter's load is $0$. For a project $p$, the following are equivalent.
--   1. Sequential Phragmén can select $p$ next. That is, $p$ is affordable ($p\notin S$ and $c(S)+c(p)\le B$), and there is a time $t$ at which the supporters of $p$ have earned exactly $c(p)$, while no affordable project $q$ is fully earned at any earlier time $s<t$.
--   2. Value-Greedy with approval satisfaction $\mu\equiv1$ can select $p$ next. That is, $p$ is affordable and maximizes the value for money
--   $$
--   v(q)=\frac{|N_q|}{c(q)}
--   $$
--   among all affordable projects $q$.
--
--   So, from zero loads, Sequential Phragmén buys the project with the most supporters per unit of cost, at time $t=c(p)/|N_p|=1/v(p)$. Phragmén's first purchase therefore coincides with the first purchase of the Value-Greedy rule of Section 7.2 for approval satisfaction. The rules diverge only afterwards, when the loads of the paying voters no longer vanish.
--
--   **Formalization Note** The loads are the constant function `fun _ => 0`, and $v$ is `projectValue I (fun _ => 1)`. The set $S$ is arbitrary, so this covers a pre-selected set $P_0$ with zero initial loads, such as the Null pre-allocation.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Sequential Phragmén) and Section 7.2 (Greedy for general satisfaction, value for money).

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_zero_load_step_iff_value_greedy_step {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (S : Finset P) (p : P) :
    (AffordableAt I B S p ∧ ∃ t, phragmenEarned I (fun _ => 0) p t = I.cost p ∧
        ∀ q, AffordableAt I B S q → ∀ s < t, phragmenEarned I (fun _ => 0) q s < I.cost q) ↔
      (AffordableAt I B S p ∧ ∀ q, AffordableAt I B S q →
        projectValue I (fun _ => 1) q ≤ projectValue I (fun _ => 1) p) := by sorry

end MixedPB
