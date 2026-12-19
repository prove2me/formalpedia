-- Prove2me | Theorems.hex_99.hex_95.Thm_ChoresWMMS_claim_6_zero_case
-- name    : ChoresWMMS.claim_6_zero_case
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:38:32.956981+00:00
-- url     : https://prove2.me/theorems/9995942e-843c-5cf2-b7b1-86511d9f00ab
-- title:
--   Claim 6: if $v^\star_i(e_s)=0$ then $v^\star_i([1,s])=\sum_q W_q=1\ge v_i([1,s])$
-- statement:
--   This formalizes the case $v^\star_i(e_s)=0$ in the proof of Claim 6 (Section 4.2, p. 12), which the paper rules out as follows: "In this case, by the definition of $v^\star_i$, all proxy costs after $s$ are also zero, and hence $\sum_{q=1}^{s}v^\star_i(e_q)=\sum_{q=1}^{|M|}v^\star_i(e_q)$ … Since the construction of $v^\star_i$ preserves the total cost, the right-hand side equals $\sum_{q=1}^{|M|}v_i(e_q)$, contradicting the nonnegativity of all costs."
--
--   Let $I$ be a canonical instance with groups $G_1,\dots,G_k$, group weights $w_1>\dots>w_k$, sizes $n_1,\dots,n_k$ and group totals $W_q=n_qw_q$. Fix a group index $1\le i\le k$ whose threshold $L_i=(W_1+\dots+W_{i-1})/w_i$ is an integer, and any agent $a$. If $v^\star_i(e_s)=0$ for an item index $s$, then:
--
--   1. $v^\star_i(e_h)=0$ for every $h\ge s$;
--   2. the proxy cost of the prefix already carries the full total,
--   $$
--   v^\star_i([1,s])=\sum_{q=1}^{k}W_q ;
--   $$
--   3. this total is $1$, that is, $\sum_{q=1}^{k}W_q=w_1+\dots+w_n=1$;
--   4. consequently the prefix inequality of Claim 6 cannot fail at $s$:
--   $$
--   v_a([1,s])\le v^\star_i([1,s]) .
--   $$
--
--   Item 4 is why the smallest violating index $s$ in the proof of Claim 6 must satisfy $v^\star_i(e_s)>0$.
--
--   **Formalization Note** The integrality of $L_i$ is passed as a hypothesis `threshold I r = L` with `L : ℕ`, as in `ChoresWMMS.claim_6_proxy_total`; the paper uses $L_i$ as an item index throughout. The interval $[1,s]$ is `itemInterval 1 s`, and $v^\star_i([1,s])$ is `proxySum I r 1 s`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, proof of Claim 6, p. 12: 'We first rule out the case v*_i(e_s) = 0. In this case, by the definition of v*_i, all proxy costs after s are also zero, and hence sum_{q=1}^{s} v*_i(e_q) = sum_{q=1}^{|M|} v*_i(e_q). ... Since the construction of v*_i preserves the total cost, the right-hand side equals sum_{q=1}^{|M|} v_i(e_q), contradicting the nonnegativity of all costs. Therefore v*_i(e_s) > 0.'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem claim_6_zero_case {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m))
    (hI : IsCanonical I) (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ numGroups I) (L : ℕ)
    (hL : threshold I r = L) (a : Fin n) (s : ℕ) (hs0 : proxyCost I r s = 0) :
    (∀ h : ℕ, s ≤ h → proxyCost I r h = 0) ∧
    proxySum I r 1 s = ∑ q ∈ Icc 1 (numGroups I), groupTotal I q ∧
    ∑ q ∈ Icc 1 (numGroups I), groupTotal I q = 1 ∧
    I.cost a (itemInterval 1 s) ≤ proxySum I r 1 s := by sorry

end ChoresWMMS
