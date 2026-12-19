-- Prove2me | Theorems.hex_68.hex_d5.Thm_ChoresWMMS_early_blocks_to_early_groups
-- name    : ChoresWMMS.early_blocks_to_early_groups
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:43:12.471468+00:00
-- url     : https://prove2.me/theorems/68d513c9-fed3-5914-a5c4-2e74b28643a2
-- title:
--   Items of $M_1\cup\dots\cup M_i$ go to $G_1\cup\dots\cup G_i$; in particular $M^2_2$ goes to $G_1\cup G_2$
-- statement:
--   This is the remark in the proof of Claim 13 (Appendix C.1, p. 33): "the items in $M^2_2$ can only be allocated to agents in $G_1$ or $G_2$ by Observation 1". We also prove its general form, which is used throughout the induction.
--
--   Let $0<\epsilon<1$, let $k>4/\epsilon^2$, and let $I$ be the Theorem 4 instance with $\Delta=2^k$, agent groups $G_1,\dots,G_k$ and item blocks $M_1,\dots,M_k$. Let $A$ be an allocation that is $\beta$-WMMS for some $\beta<2$. Then:
--
--   1. For every $1\le i\le k-1$, every item of $M_1\cup\dots\cup M_i$ is allocated to an agent of $G_1\cup\dots\cup G_i$.
--   2. In particular, every item of $M^2_2$ is allocated to an agent of $G_1\cup G_2$.
--
--   The reason is that $M_1\cup\dots\cup M_i\subseteq B_{i+1}=M_1\cup\dots\cup M_i\cup T_{i+1}$. By Observation 1, all items of $B_{i+1}$ go to $G_1\cup\dots\cup G_i$.
--
--   **Formalization Note** An allocation is a map `A : T4Item k → T4Agent k`. `T4.agentGroup` and `T4.itemGroup` are the 1-based group and block indices of an agent and an item, and `T4.isM2 2 x` says $x\in M^2_2$. The statement is proved from the platform theorem `ChoresWMMS.observation_1_direct` (Observation 1 for every $\beta<2$).
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.1, proof of Claim 13, p. 33: 'Note that the items in M_2^2 can only be allocated to agents in G1 or G2 by Observation 1.' (Observation 1, p. 32; B_i defined in Section 5.1, p. 16).

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem early_blocks_to_early_groups (ϵ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) (k : ℕ) [NeZero k]
    (hk : 4 / ϵ ^ 2 < k) (A : T4Item k → T4Agent k) (β : ℝ) (hβ : β < 2)
    (hA : IsApproxWMMS (thm4Instance k) β A) :
    (∀ (i : ℕ), 1 ≤ i → i ≤ k - 1 → ∀ x : T4Item k, T4.itemGroup x ≤ i →
      T4.agentGroup (A x) ≤ i) ∧
    (∀ x : T4Item k, T4.isM2 2 x = true → T4.agentGroup (A x) ≤ 2) := by sorry

end ChoresWMMS
