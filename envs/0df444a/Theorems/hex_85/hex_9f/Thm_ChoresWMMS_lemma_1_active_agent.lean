-- Prove2me | Theorems.hex_85.hex_9f.Thm_ChoresWMMS_lemma_1_active_agent
-- name    : ChoresWMMS.lemma_1_active_agent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:06:28.766095+00:00
-- url     : https://prove2.me/theorems/859fa7f3-2cbf-56ad-844b-c501d2639bc2
-- title:
--   Lemma 1 proof: $\mathrm{sc}^{h-1}(N)<3W_1+\dots+3W_p$ leaves an active agent in $G_1\cup\dots\cup G_p$
-- statement:
--   This is the counting step in the proof of Lemma 1 (Section 4.2), which reduces Lemma 1 to Claim 5.
--
--   Let $(N,M,w,v)$ be an instance with positive weights and nonnegative costs, with items $e_1,\dots,e_m$. Consider any assignment of the first items to agents, in which $A^{h-1}_{a}$ denotes the items $e_1,\dots,e_{h-1}$ given to agent $a$. Let
--   $$\mathrm{sc}^{h-1}(N)=\sum_{a\in N} v_a\bigl(A^{h-1}_a\bigr)$$
--   be the social cost after round $h-1$. Group the agents by weight, $G_1$ the heaviest, with group totals $W_r = n_r w_r$. Fix an index $p\ge0$ and suppose:
--
--   1. every agent $a$ in $G_1\cup\dots\cup G_p$ has $v_a(e_h)\le w_a$ (in the paper this follows from Claim 1, since $L_p\le h-1$);
--   2. $\mathrm{sc}^{h-1}(N) < 3W_1+3W_2+\dots+3W_p$.
--
--   Then some agent of $G_1\cup\dots\cup G_p$ is active in round $h$. That is, she has not exited, $v_a(A^{h-1}_a)<3w_a$, and she may receive $e_h$, $v_a(e_h)\le w_a$. In particular $N_h\neq\emptyset$.
--
--   This is the sentence "If $\mathrm{sc}^{h-1}(N)<3W_1+\dots+3W_p$, then at least one agent in $G_1\cup\dots\cup G_p$ can still receive $e_h$". Combined with Claim 5, it shows that Algorithm 1 never meets an item without an active agent.
--
--   **Formalization Note** The partial assignment is `own : Fin m → Option (Fin n)` (only its values on $e_1,\dots,e_{h-1}$ matter), the item $e_h$ is `e` with `e.val = h - 1`, the agents of $G_1\cup\dots\cup G_p$ are `agentsInGroups I 1 (p+1)`, and $N_h$ is `activeSet I own e`. No run property of Algorithm 1 is needed.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, p. 10, proof of Lemma 1: 'By Claim 1, every agent a_{i,j} in G_1 u ... u G_p has value no greater than w_i for item e_h. If sc^{h-1}(N) < 3W_1 + ... + 3W_p, then at least one agent in G_1 u ... u G_p can still receive e_h. Hence N_h != emptyset'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem lemma_1_active_agent {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : I.Valid)
    (own : Fin m → Option (Fin n)) (e : Fin m) (p : ℕ)
    (hcl : ∀ a ∈ agentsInGroups I 1 (p + 1), I.v a e ≤ I.w a)
    (hsc : socialCost I own e.val univ < ∑ r ∈ Icc 1 p, 3 * groupTotal I r) :
    ∃ a ∈ agentsInGroups I 1 (p + 1), a ∈ activeSet I own e := by sorry

end ChoresWMMS
