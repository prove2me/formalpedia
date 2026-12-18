-- Prove2me | Theorems.hex_9f.hex_88.Thm_ChoresWMMS_claim_6_proxy_total
-- name    : ChoresWMMS.claim_6_proxy_total
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:14:51.513088+00:00
-- url     : https://prove2.me/theorems/9f88c887-5813-5c51-8964-68a7e828d77b
-- title:
--   Claim 6: the proxy cost $v^\star_r$ has total $W_1+\dots+W_k$
-- statement:
--   This is the fact, used in the proof of Claim 6 (Section 4, p. 12), that "the construction of $v^\star_i$ preserves the total cost".
--
--   Let the agents be partitioned into groups $1,\dots,k$ by weight. Group $q$ has weight $w_q$, $n_q$ agents and total weight $W_q=n_qw_q$. For a group $r$, let
--
--   $$
--   L_r=\frac{\sum_{j<r}W_j}{w_r},
--   $$
--
--   and assume $L_r$ is a natural number, as it is in a canonical instance. The proxy cost $v^\star_r$ assigns to the $h$-th item ($h\ge1$) the value
--
--   $$
--   v^\star_r(e_h)=\begin{cases}w_r,& h\le L_r+n_r,\\ w_{r+1},& L_r+n_r<h\le L_r+n_r+n_{r+1},\\ \ \vdots\\ w_k,& L_r+n_r+\dots+n_{k-1}<h\le L_r+n_r+\dots+n_k,\\ 0,& h>L_r+n_r+\dots+n_k.\end{cases}
--   $$
--
--   Then for every $H\ge L_r+n_r+\dots+n_k$,
--
--   $$
--   \sum_{h=1}^{H}v^\star_r(e_h)=W_1+W_2+\dots+W_k .
--   $$
--
--   In a canonical instance the right-hand side is $\sum_l w_l=1=v_i(M)$. So once its support fits within the items, the proxy cost function has the same total as the real cost function. This is the step in the proof of Claim 6 that rules out $v^\star_i(e_s)=0$.
--
--   **Formalization Note.** Weights must be positive and costs non-negative (`I.Valid`). The integrality of $L_r$ is the hypothesis `threshold I r = L` with $L\in\mathbb N$. $v^\star_r$ is `proxyCost`, and $\sum_{h=1}^H v^\star_r(e_h)$ is `proxySum I r 1 H`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4, p. 12: definition of the proxy cost v*_i and, in the proof of Claim 6, 'Since the construction of v*_i preserves the total cost, the right-hand side equals sum_{q=1}^{|M|} v_i(e_q)'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem claim_6_proxy_total {n m : ℕ} (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r : ℕ)
    (hr1 : 1 ≤ r) (hrk : r ≤ numGroups I) (L : ℕ) (hL : threshold I r = L) (H : ℕ)
    (hH : L + ∑ s ∈ Icc r (numGroups I), groupSize I s ≤ H) :
    proxySum I r 1 H = ∑ q ∈ Icc 1 (numGroups I), groupTotal I q := by sorry

end ChoresWMMS
