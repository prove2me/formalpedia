-- Prove2me | Theorems.hex_69.hex_8c.Thm_ChoresWMMS_observation_1_direct
-- name    : ChoresWMMS.observation_1_direct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:51:43.880838+00:00
-- url     : https://prove2.me/theorems/698c833e-2b8c-59b3-b615-956ea499b3a6
-- title:
--   Observation 1 for every $\beta<2$: in a $\beta$-WMMS allocation, $B_{i+1}$ goes to $G_1\cup\dots\cup G_i$
-- statement:
--   This is Observation 1 of Appendix C.1, stated for every approximation ratio $\beta<2$ and proved by the paper's direct argument.
--
--   Let $0<\epsilon<1$, let $k>4/\epsilon^2$ be an integer, and let $I$ be the instance of Theorem 4. In $I$, group $G_j$ has $n_j=\Delta^{j-1}$ agents of weight $w_j$, and $B_j = M_1\cup\dots\cup M_{j-1}\cup T_j$. Let $A$ be an allocation of $I$ that is $\beta$-WMMS for some
--   $$\beta<2 .$$
--   Then for every $1\le i\le k-1$, all items of $B_{i+1}$ are allocated to agents of $G_1\cup\dots\cup G_i$.
--
--   The paper states Observation 1 under the hypothesis $\beta<2-\epsilon$ and justifies it as follows: "no agent in $G_i$ can obtain any item in $B_i$, since each item in $B_i$ has cost $2w_i$ to them, and allocating any single item breaks the approximation of 2". This argument only needs $\beta<2$. It also uses $B_{i+1}\subseteq B_j$ for $j\ge i+1$, and $\mathrm{WMMS}_j=w_j$ (Lemma 2).
--
--   **Formalization Note** Groups are 1-based (`T4.agentGroup`), and $B_j$ is the indicator `T4.inB j`. The hypothesis $i\le k-1$ is kept from the statement of Observation 1 although the proof does not need it. The equality $\mathrm{WMMS}_j=w_j$ is imported from the platform theorem `ChoresWMMS.lemma_2`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.1, p. 32, proof of Theorem 4: 'Observe that, in A, no agent in G_i can obtain any item in B_i, since each item in B_i has cost 2w_i to them, and allocating any single item breaks the approximation of 2. Therefore, we have the following simple observation. Observation 1. For each i in [k-1], all the items in B_{i+1} are allocated to the agents in G_1 u ... u G_i.'

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem observation_1_direct (ϵ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) (k : ℕ) [NeZero k]
    (hk : 4 / ϵ ^ 2 < k) (A : T4Item k → T4Agent k) (β : ℝ) (hβ : β < 2)
    (hA : IsApproxWMMS (thm4Instance k) β A) (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k - 1)
    (x : T4Item k) (hx : T4.inB (i + 1) x = true) :
    T4.agentGroup (A x) ≤ i := by sorry

end ChoresWMMS
