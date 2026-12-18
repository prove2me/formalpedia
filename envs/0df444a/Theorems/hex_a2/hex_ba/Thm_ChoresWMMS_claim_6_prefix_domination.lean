-- Prove2me | Theorems.hex_a2.hex_ba.Thm_ChoresWMMS_claim_6_prefix_domination
-- name    : ChoresWMMS.claim_6_prefix_domination
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:02:59.076516+00:00
-- url     : https://prove2.me/theorems/a2ba9dca-bdc7-57a1-af40-7d284ce9df66
-- title:
--   Claim 6: $v_i(e_h)>w_i=v^\star_i(e_h)$ for $h\le d_i$, $v_i(e_s)\le w_i$ for $s>d_i$
-- statement:
--   This collects the elementary facts about the cut-off $d$ used in the proof of Claim 6 (Section 4, p. 12).
--
--   Let $I$ be a canonical instance, let $1\le r\le k$ be a group with weight $w_r$, and let $a$ be any agent. Let $d$ be the largest index $h$ with $v_a(e_h)>w_r$, or $d=0$ if there is none; for the delegate $a_r$ this is $d_r$. Then:
--
--   1. every item up to $d$ is expensive: $v_a(e_h)>w_r$ for $1\le h\le d$ (this uses the IDO order);
--   2. every item after $d$ is cheap: $v_a(e_s)\le w_r$ for $s>d$ ("Because $s>d_i$, $v_i(e_s)\le w_i$");
--   3. the proxy cost equals $w_r$ on $[1,d]$: $v^\star_r(e_h)=w_r$ for $h\le d$;
--   4. consequently,
--   $$
--   v_a([1,d])=\sum_{q=1}^{d}v_a(e_q)\ \ge\ \sum_{q=1}^{d}v^\star_r(e_q)=v^\star_r([1,d]) .
--   $$
--
--   Item 4 is the inequality $\sum_{q=1}^{d_i}v_i(e_q)\ge\sum_{q=1}^{d_i}v^\star_i(e_q)$, which the paper calls "obvious since for each $1\le h\le d_i$, $v_i(e_h)>w_i$ while $v^\star_i(e_h)=w_i$".
--
--   **Formalization Note.** $d$ is `lastAbove I a (groupWeight I r)`, $v^\star_r$ is `proxyCost I r`, and $[1,d]$ is `itemInterval 1 d`. Item 3 uses $d\le L_r$ (`ChoresWMMS.d_le_L`, proved on the platform).
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4, p. 12, proof of Claim 6: 'Because s > d_i, v_i(e_s) <= w_i' and 'sum_{q=1}^{d_i} v_i(e_q) >= sum_{q=1}^{d_i} v*_i(e_q), which is obvious since for each 1 <= h <= d_i, v_i(e_h) > w_i while v*_i(e_h) = w_i'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem claim_6_prefix_domination {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ numGroups I) (a : Fin n) :
    (∀ e : Fin m, e.val + 1 ≤ lastAbove I a (groupWeight I r) → groupWeight I r < I.v a e) ∧
    (∀ e : Fin m, lastAbove I a (groupWeight I r) < e.val + 1 → I.v a e ≤ groupWeight I r) ∧
    (∀ h : ℕ, h ≤ lastAbove I a (groupWeight I r) → proxyCost I r h = groupWeight I r) ∧
    proxySum I r 1 (lastAbove I a (groupWeight I r)) ≤
      I.cost a (itemInterval 1 (lastAbove I a (groupWeight I r))) := by sorry

end ChoresWMMS
