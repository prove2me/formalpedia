-- Prove2me | Theorems.hex_a8.hex_0b.Thm_ChoresWMMS_claim_6_heavy_items_fit
-- name    : ChoresWMMS.claim_6_heavy_items_fit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:55:28.384658+00:00
-- url     : https://prove2.me/theorems/a80b4769-334e-513a-9795-e829387b97a9
-- title:
--   Claim 6: items costing more than $w_p$ lie in bundles of $G_1\cup\dots\cup G_{p-1}$, so $v_i([1,s])\le v_i(\bar B)$
-- statement:
--   This formalizes the step in the proof of Claim 6 (Section 4.2, p. 13): "Since $v_i(e_h)>w_p$ for all $h\le s$, each of the first $s$ items needs to fit in $\bar B$", which gives the first inequality $v_i(\bar B)\ge\sum_{q\le s}v_i(e_q)$ of the paper's chain. The same argument appears in the proof of Claim 1 (Appendix B.1): "the first $h$ items cannot be in any $B_{p,q}$ with $p\ge r$".
--
--   Let $a$ be an agent with $\mathrm{WMMS}_a=w_a$, and let $B$ be a WMMS-defining partition for $a$. Let $1\le p\le k$ be a group index with group weight $w_p$, and write $\bar B$ for the set of items that $B$ assigns to agents of $G_1\cup\dots\cup G_{p-1}$. Then:
--
--   1. every item $e$ with $v_a(e)>w_p$ is assigned by $B$ to an agent of one of the groups $G_1,\dots,G_{p-1}$, so $e\in\bar B$;
--   2. if $v_a(e_h)>w_p$ for every $h\le s$, then
--   $$
--   v_a([1,s])\le v_a(\bar B).
--   $$
--
--   **Formalization Note** Partitions are maps $B:M\to N$. The agents of $G_1\cup\dots\cup G_{p-1}$ form `agentsInGroups I 1 p`, and $[1,s]$ is `itemInterval 1 s`. Only positivity of weights and nonnegativity of costs (`I.Valid`) and $\mathrm{WMMS}_a=w_a$ are assumed.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, proof of Claim 6, p. 13: 'Let B be an arbitrary WMMS partition for a_i and let B = union_{q=1}^{p-1} union_{r=1}^{n_q} B_{q,r}. Since v_i(e_h) > w_p for all h <= s, each of the first s items needs to fit in B. Therefore, v_i(B) >= sum_{q=1}^{d_i} v_i(e_q) + sum_{q=d_i+1}^{s} v_i(e_q) ...'; also Appendix B.1, proof of Claim 1, p. 30.

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem claim_6_heavy_items_fit {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hv : I.Valid)
    (a : Fin n) (hW : WMMS I a = I.w a) (B : Fin m → Fin n) (hB : IsWMMSDefining I a B)
    (p : ℕ) (hp1 : 1 ≤ p) (hpk : p ≤ numGroups I) :
    (∀ e : Fin m, groupWeight I p < I.v a e → B e ∈ agentsInGroups I 1 p) ∧
    ∀ s : ℕ, (∀ e : Fin m, e.val + 1 ≤ s → groupWeight I p < I.v a e) →
      I.cost a (itemInterval 1 s) ≤
        I.cost a (univ.filter fun e => B e ∈ agentsInGroups I 1 p) := by sorry

end ChoresWMMS
