-- Prove2me | Theorems.hex_81.hex_25.Thm_ChoresWMMS_claim_6_first_violation
-- name    : ChoresWMMS.claim_6_first_violation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:35:05.559666+00:00
-- url     : https://prove2.me/theorems/81250de8-996d-51c6-93cc-c4de786c21b9
-- title:
--   Claim 6 step: for $s>d_i$, $v_i(e_s)\le w_i$, and $v_i(e_s)>v^\star_i(e_s)$ forces $s>d_i+n_i$
-- statement:
--   This formalizes two sentences from the proof of Claim 6 (Section 4.2, p. 12): "Because $s>d_i$, $v_i(e_s)\le w_i$. The above inequalities combined indicate that $s>d_i+n_i$."
--
--   Let $I$ be a canonical instance with groups $G_1,\dots,G_k$, group weights $w_1>\dots>w_k$ and group sizes $n_1,\dots,n_k$. Fix $1\le i\le k$ and an agent $a$ with cost function $v_a$. Let
--   $$
--   d=\max\{h : v_a(e_h)>w_i\}\qquad(d=0\ \text{if no such item exists}),
--   $$
--   which is $d_i$ for the delegating agent $a=a_i$. Let $L_i=(W_1+\dots+W_{i-1})/w_i$, and let $v^\star_i$ be the proxy cost function. Then:
--
--   1. every item after position $d$ is cheap: if $s>d$, then $v_a(e_s)\le w_i$;
--   2. if moreover $v_a(e_s)>v^\star_i(e_s)$, then $s$ lies beyond the first block of the proxy cost:
--   $$
--   s>L_i+n_i\qquad\text{and in particular}\qquad s>d+n_i .
--   $$
--
--   In the proof of Claim 6, item 2 is applied to the smallest index $s$ at which the prefix inequality first fails.
--
--   **Formalization Note** $d$ is `lastAbove I a (groupWeight I i)`, so `lastExpensive I del i` is the special case $a=$ `del i`. The item $e_s$ is a term `e : Fin m` with $s$ = `e.val + 1`. The bound $s>d+n_i$ is stated with both sides cast to $\mathbb R$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, proof of Claim 6, p. 12: 'Also, since the above inequality does not hold for s - 1, we have v_i(e_s) > v*_i(e_s). Because s > d_i, v_i(e_s) <= w_i. The above inequalities combined indicate that s > d_i + n_i.'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem claim_6_first_violation {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m))
    (hI : IsCanonical I) (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ numGroups I) (a : Fin n) :
    (∀ e : Fin m, lastAbove I a (groupWeight I r) < e.val + 1 → I.v a e ≤ groupWeight I r) ∧
    (∀ e : Fin m, lastAbove I a (groupWeight I r) < e.val + 1 →
      proxyCost I r (e.val + 1) < I.v a e →
      threshold I r + (groupSize I r : ℝ) < e.val + 1 ∧
        ((lastAbove I a (groupWeight I r) + groupSize I r : ℕ) : ℝ) < e.val + 1) := by sorry

end ChoresWMMS
