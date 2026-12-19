-- Prove2me | Theorems.hex_5f.hex_03.Thm_MixedPB_seq_phragmen_load_update_adds_cost
-- name    : MixedPB.seq_phragmen_load_update_adds_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:50:08.131711+00:00
-- url     : https://prove2.me/theorems/5f03e811-2aa1-5a9c-968f-86f4bcbf7dbc
-- title:
--   Sequential Phragmén: the load update distributes exactly $c(p)$
-- statement:
--   This is the load bookkeeping of the adapted Sequential Phragmén rule (Appendix E).
--
--   Consider a PB instance with voters $N=\{1,\dots,n\}$ and project costs $c$. Let $(\ell_i)_{i\in N}$ be the current voter loads; after pre-allocation, some loads may exceed the current time. Let $p$ be a project with supporter set $N_p$, and let $t$ be a time at which the supporters of $p$ can afford it under the adapted affordability condition:
--
--   $$
--   \sum_{i\in N_p}\max(0,\,t-\ell_i)=c(p).
--   $$
--
--   When $p$ is bought at time $t$, every supporter's load is raised to $t$ unless it already exceeds $t$. Every other load is unchanged:
--
--   $$
--   \ell'_i=\begin{cases}\max(\ell_i,t) & i\in N_p,\\ \ell_i & i\notin N_p.\end{cases}
--   $$
--
--   Then:
--
--   1. The total load increases by exactly the cost of $p$: $\displaystyle\sum_{i\in N}\ell'_i=\sum_{i\in N}\ell_i+c(p)$.
--   2. No load decreases: $\ell_i\le\ell'_i$ for every voter $i$.
--   3. Every supporter of $p$ ends with load at least $t$: $t\le\ell'_i$ for $i\in N_p$.
--
--   By induction over a run, the total load at any point equals the total initial load (the pre-allocated spending) plus the total cost of the projects bought. So the adapted rule distributes each project's cost exactly among its supporters, as in the original Sequential Phragmén.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E 'Adapting Other Rules', paragraph 'Sequential Phragmén' (adapted affordability condition sum_{i in N_p} max(0, b_i - l_i) = c(p) and load update l_i = b_i)

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

open MixedPB

namespace MixedPB

theorem seq_phragmen_load_update_adds_cost {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ)
    (ht : ∑ i ∈ supporters I p, max 0 (t - ℓ i) = I.cost p) :
    ∑ i, (if i ∈ supporters I p then max (ℓ i) t else ℓ i) = ∑ i, ℓ i + I.cost p ∧
    (∀ i, ℓ i ≤ (if i ∈ supporters I p then max (ℓ i) t else ℓ i)) ∧
    (∀ i ∈ supporters I p, t ≤ (if i ∈ supporters I p then max (ℓ i) t else ℓ i)) := by sorry

end MixedPB
