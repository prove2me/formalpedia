-- Prove2me | Theorems.hex_4b.hex_49.Thm_ChoresWMMS_claim_6
-- name    : ChoresWMMS.claim_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:04.84755+00:00
-- url     : https://prove2.me/theorems/4b49c723-e79c-5b79-9cae-2f633bce751f
-- title:
--   Claim 6 — true cost is at most the proxy cost after d_i
-- statement:
--   In a canonical instance, let $a$ be an agent of group $r$ and $d$ the largest index $h$ with $v_a(e_h)>w_r$ ($0$ if none). For every $j$ with $d<j\le m$, $v_a([d+1,j])\le v^*_r([d+1,j])$.
--
--   Differences from the source:
--   - reading: 'for any cost function v_i(·)' of the delegate a_i, j > d_i → for the cost function of any agent a of group r (with its own d), d < j ≤ m; reason: the claim's argument uses only that a belongs to G_r of a canonical instance; the delegate is one such agent; j ranges over item indices
--   - encoding: groups G_1..G_k of equal-weight agents, w_1 > ⋯ > w_k, n_i, W_i, L_r (1-based) → groupOf, groupWeight, groupSize, groupTotal and threshold computed from the distinct weights (1-based groups); item e_h is e : Fin m with h = e.val + 1; reason: same objects on canonical instances
-- source:
--   arXiv:2510.06581v2, Claim 6, p. 12

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

/-- Claim 6 (arXiv:2510.06581v2, p. 12): for an agent `a` of group `r` of a canonical instance,
with `d = max {h : v_a(e_h) > w_r}` (`0` if none), every stretch `[d + 1, j]` (`d < j ≤ m`) costs
`a` at most its proxy cost: `v_a([d + 1, j]) ≤ v*_r([d + 1, j])`. -/
theorem claim_6 {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (a : Fin n) (j : ℕ) (hj : lastAbove I a (groupWeight I (groupOf I a)) < j) (hjm : j ≤ m) :
    I.cost a (itemInterval (lastAbove I a (groupWeight I (groupOf I a)) + 1) j) ≤
      proxySum I (groupOf I a) (lastAbove I a (groupWeight I (groupOf I a)) + 1) j := by sorry

end ChoresWMMS
