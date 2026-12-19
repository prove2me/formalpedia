-- Prove2me | Theorems.hex_57.hex_cb.Thm_ChoresWMMS_ELB_forbidden_edges
-- name    : ChoresWMMS.ELB.forbidden_edges
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:04:56.300207+00:00
-- url     : https://prove2.me/theorems/57cb261f-d501-58bd-b9d7-8af56598f9b6
-- title:
--   Below factor $q$, nonroot agents receive only later-block chores
-- statement:
--   Below factor $q$, nonroot agents can only receive chores from later blocks.
--
--   Consider the lower-bound instance $I_{t,K}$ ($t\ge4$, $K\ge t+1$) with $q=(1+1/t)^{t-3}$. Let $A$ be an $\alpha$-WMMS allocation with $\alpha<q$. If a chore $h$ (in block $b$) is given to a nonroot agent (in group $a\ge1$), then
--   $$
--   a<b ,
--   $$
--   that is, the chore comes from a strictly later block than the agent's own group.
--
--   This is the "forbidden edge" step of the lower-bound proof of Theorem 5.2. A chore from the agent's own or an earlier block costs her $1/n_a$, while $\alpha\mu_a\le\alpha/(q\,n_a)<1/n_a$ by Lemma 5.5. Consequently every chore received by a nonroot agent costs her exactly its price $1/n_b$, which drives the counting bound $\gamma(I_{t,K})\ge qK/(K+t-1)$.
--
--   **Formalization Note** Groups and blocks are 0-indexed (the root is group $0$), and $n_a=2^a$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 5.3, p. 14: 'Suppose α < q. For every nonroot group i ≥ 2, an item from its own or an earlier block costs 1/n_i, whereas αµ_i ≤ α/(q n_i) < 1/n_i. Such an assignment is impossible. Hence every item received by a nonroot agent comes from a later block'.

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

namespace ChoresWMMS.ELB

open Finset

theorem forbidden_edges (t : ℕ) (ht : 4 ≤ t) (K : ℕ) [NeZero K] (hK : t + 1 ≤ K) (α : ℝ) (hα : α < q t)
    (A : Node K → Node K) (hA : IsApproxWMMS (inst t K) α A) (h : Node K)
    (hroot : ((A h).1 : ℕ) ≠ 0) : ((A h).1 : ℕ) < (h.1 : ℕ) := by sorry

end ChoresWMMS.ELB
