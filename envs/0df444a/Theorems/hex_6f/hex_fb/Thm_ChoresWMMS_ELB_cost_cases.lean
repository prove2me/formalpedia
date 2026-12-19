-- Prove2me | Theorems.hex_6f.hex_fb.Thm_ChoresWMMS_ELB_cost_cases
-- name    : ChoresWMMS.ELB.cost_cases
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:54:26.660285+00:00
-- url     : https://prove2.me/theorems/6ffbc62e-d5a6-5f5e-8a1c-31101b108e0c
-- title:
--   Costs of $I_{t,K}$: $1/n_a$ for $b\le a$, $1/n_b$ for $b>a$ (eq. (26))
-- statement:
--   Case form of the costs of the lower-bound instance $I_{t,K}$ (eq. (26) and Table 2).
--
--   In $I_{t,K}$, group $G_a$ and block $M_b$ have $n_a=2^a$ and $n_b=2^b$ members (0-indexed). An agent $x\in G_a$ values a chore $h\in M_b$ at
--   $$
--   v_x(h)=\frac1{\max\{n_a,n_b\}}=\begin{cases}1/n_a,& b\le a,\\ 1/n_b,& b>a.\end{cases}
--   $$
--   Moreover:
--
--   1. the root agent ($a=0$) values every chore at its price $1/n_b$;
--   2. every agent of group $a$ values every chore at most $1/n_a$.
--
--   This is the "plateau" structure of Table 2: in row $a$ the cost is constant, equal to $1/n_a$, on the agent's own and all earlier blocks, and equals the block price $1/n_b$ on later blocks. Item 1 is the fact "the root also values every item at its price" used in the counting step of Theorem 5.2.
--
--   **Formalization Note** Groups and blocks are 0-indexed (the root is group $0$); the first conjunct is the case $b\le a$, the second the case $a<b$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 5.1, eq. (26) and Table 2, p. 12: 'For an item h ∈ M_j, every agent in group G_i has cost v_i(h) = 1/max{n_i, n_j} = 1/n_i if j ≤ i, 1/n_j if j > i'; Table 2: 'The plateau in row i covers its own and all earlier blocks'; Section 5.3, p. 14: 'The root also values every item at its price.'

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

namespace ChoresWMMS.ELB

open Finset

theorem cost_cases (t K : ℕ) (x h : Node K) :
    ((h.1 : ℕ) ≤ (x.1 : ℕ) → (inst t K).v x h = 1 / 2 ^ (x.1 : ℕ)) ∧
    ((x.1 : ℕ) < (h.1 : ℕ) → (inst t K).v x h = 1 / 2 ^ (h.1 : ℕ)) ∧
    ((x.1 : ℕ) = 0 → (inst t K).v x h = 1 / 2 ^ (h.1 : ℕ)) ∧
    (inst t K).v x h ≤ 1 / 2 ^ (x.1 : ℕ) := by sorry

end ChoresWMMS.ELB
