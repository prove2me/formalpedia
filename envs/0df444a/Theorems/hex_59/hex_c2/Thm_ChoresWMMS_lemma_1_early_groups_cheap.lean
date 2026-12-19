-- Prove2me | Theorems.hex_59.hex_c2.Thm_ChoresWMMS_lemma_1_early_groups_cheap
-- name    : ChoresWMMS.lemma_1_early_groups_cheap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:05:44.402259+00:00
-- url     : https://prove2.me/theorems/59c2f027-7ad4-5b27-a58a-d6c547214e28
-- title:
--   Lemma 1 proof: if $L_p\le h-1$, every agent of $G_1\cup\dots\cup G_p$ has $v_a(e_h)\le w_a$
-- statement:
--   This formalizes a sentence in the proof of Lemma 1 (Section 4.2, p. 10): "Denote by $p$ the largest group index such that $L_p\le h-1$. By Claim 1, every agent $a_{i,j}$ in $G_1\cup\dots\cup G_p$ has value no greater than $w_i$ for item $e_h$."
--
--   Let $I$ be a canonical instance with groups $G_1,\dots,G_k$, group weights $w_q$, and thresholds $L_q=(W_1+\dots+W_{q-1})/w_q$. Let $1\le p\le k$, and let $e_h$ be an item with $L_p\le h-1$. Then:
--
--   1. $L_q<h$ for every group index $1\le q\le p$;
--   2. every agent $a\in G_1\cup\dots\cup G_p$ satisfies
--   $$
--   v_a(e_h)\le w_a .
--   $$
--
--   Item 2 is exactly the hypothesis of `ChoresWMMS.lemma_1_active_agent`: if moreover $\mathrm{sc}^{h-1}(N)<3W_1+\dots+3W_p$, some agent of $G_1\cup\dots\cup G_p$ can still receive $e_h$.
--
--   **Formalization Note** The item $e_h$ is `e : Fin m` with $h=$ `e.val + 1`, so the hypothesis $L_p\le h-1$ reads `threshold I p ≤ e.val`. The agents of $G_1\cup\dots\cup G_p$ form `agentsInGroups I 1 (p + 1)`, and $w_a$ is the agent's own weight `I.w a`, equal to the weight of her group.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2 (Proof of Lemma 1), p. 10: 'Denote by p the largest group index such that L_p <= h - 1. By Claim 1, every agent a_{i,j} in G_1 u ... u G_p has value no greater than w_i for item e_h. If sc^{h-1}(N) < 3W_1 + ... + 3W_p, then at least one agent in G_1 u ... u G_p can still receive e_h.'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem lemma_1_early_groups_cheap {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m))
    (hI : IsCanonical I) (p : ℕ) (hp1 : 1 ≤ p) (hpk : p ≤ numGroups I) (e : Fin m)
    (he : threshold I p ≤ (e.val : ℝ)) :
    (∀ q, 1 ≤ q → q ≤ p → threshold I q < (e.val + 1 : ℕ)) ∧
    ∀ a ∈ agentsInGroups I 1 (p + 1), I.v a e ≤ I.w a := by sorry

end ChoresWMMS
