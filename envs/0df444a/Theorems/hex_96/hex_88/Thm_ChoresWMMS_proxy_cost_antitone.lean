-- Prove2me | Theorems.hex_96.hex_88.Thm_ChoresWMMS_proxy_cost_antitone
-- name    : ChoresWMMS.proxy_cost_antitone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:10:20.439351+00:00
-- url     : https://prove2.me/theorems/9688fe75-dc5a-5130-ad2f-1a26fe22205d
-- title:
--   Proxy cost $v^\star_i(e_h)$ is nonnegative, non-increasing in $h$, and zero after its first zero
-- statement:
--   This records the shape of the proxy cost function $v^\star_i$ of Section 4.2 (p. 12), as used in the proof of Claim 6.
--
--   Let the groups be $G_1,\dots,G_k$ with weights $w_1>w_2>\dots>w_k>0$ and sizes $n_1,\dots,n_k$, and let $L_i=(W_1+\dots+W_{i-1})/w_i$ with $W_q=n_qw_q$. For a group index $1\le i\le k$, the proxy cost of the $h$-th item is
--
--   $$
--   v^\star_i(e_h)=\begin{cases}
--   w_i, & h\le L_i+n_i,\\
--   w_{i+1}, & L_i+n_i<h\le L_i+n_i+n_{i+1},\\
--   \ \vdots & \\
--   w_k, & L_i+n_i+\dots+n_{k-1}<h\le L_i+n_i+\dots+n_k,\\
--   0, & h>L_i+n_i+\dots+n_k.
--   \end{cases}
--   $$
--
--   For every instance with positive weights, every group index $i\ge1$, and all $s\le h$:
--
--   1. $v^\star_i(e_h)\ge0$;
--   2. $v^\star_i(e_h)\le v^\star_i(e_s)$, so the proxy costs are non-increasing along the item order;
--   3. if $v^\star_i(e_s)=0$, then $v^\star_i(e_h)=0$.
--
--   Item 3 is the step "by the definition of $v^\star_i$, all proxy costs after $s$ are also zero" in the proof of Claim 6. Item 2 says $v^\star_i$ lists the group weights in decreasing order along the items.
--
--   **Formalization Note** `proxyCost I r h` takes the smallest group index $q\in[r,k]$ with $h\le L_r+n_r+\dots+n_q$ and returns $w_q$, or $0$ if there is none. Only positivity of the weights (`I.Valid`) and $r\ge1$ are assumed; $h$ ranges over all natural numbers.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, pp. 11-12: definition of the proxy cost v*_i(e_h), and proof of Claim 6: 'We first rule out the case v*_i(e_s) = 0. In this case, by the definition of v*_i, all proxy costs after s are also zero'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem proxy_cost_antitone {n m : ℕ} (I : Instance (Fin n) (Fin m)) (hv : I.Valid)
    (r s h : ℕ) (hr : 1 ≤ r) (hsh : s ≤ h) :
    0 ≤ proxyCost I r h ∧
      proxyCost I r h ≤ proxyCost I r s ∧
      (proxyCost I r s = 0 → proxyCost I r h = 0) := by sorry

end ChoresWMMS
