-- Prove2me | Theorems.hex_51.hex_64.Thm_MixedPB_value_based_cost_payment_le_of_support_ge
-- name    : MixedPB.value_based_cost_payment_le_of_support_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:59:55.352895+00:00
-- url     : https://prove2.me/theorems/516474a4-dc42-5edc-a4b3-9d3e65736a76
-- title:
--   Value-Based charges at most 1/k per unit on projects with >= k supporters
-- statement:
--   **Value-Based charges at most $1/k$ per unit satisfaction on widely supported projects.**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$, project costs $c(p)>0$, approval sets $A_i$, and supporter sets $N_p$, with cost satisfaction $u_i(S)=c(S\cap A_i)$. Here a project's value is $v(p)=|N_p|$, and for any threshold value $v^*$ the Value-Based method charges voter $i$
--
--   $$
--   \pi_i=\sum_{p\in P_0\cap A_i}\frac{c(p)}{\max\{|N_p|,v^*\}} .
--   $$
--
--   If $k\ge1$ and every project $p\in P_0$ has at least $k$ supporters, $|N_p|\ge k$, then for every voter $i$
--
--   $$
--   \pi_i\ \le\ \frac{u_i(P_0)}{k}.
--   $$
--
--   This is claim (3) in Case 2 of the proof of Theorem 2. There, every project $p'$ in the subset $P_0'$ has $|N_{p'}|\ge|N_p|\ge|N'|$, so each voter $i\in N'$ pays at most $1/|N'|$ per unit satisfaction from $P_0'$.
--
--   **Formalization Note** Uses `valueBasedPayment` (with $\mu=c$), `supporters`, and `voterSatisfaction` from the platform definitions. No hypothesis on $v^*$ is needed.
-- source:
--   arXiv:2606.23320v2, Section 4, proof of Theorem 2, Case 2, claim (3)

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

/-- Claim (3) in Case 2 of the proof of Theorem 2: with cost satisfaction, if every project of
`P₀` has at least `k ≥ 1` supporters, then the Value-Based method charges each voter at most
`1 / k` per unit of satisfaction from `P₀` (for any threshold value `v*`). -/
theorem value_based_cost_payment_le_of_support_ge {n : ℕ} {P : Type*} [Fintype P]
    [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (vstar : ℝ) (k : ℕ) (hk : 0 < k)
    (hsupp : ∀ q ∈ P₀, k ≤ (supporters I q).card) (i : Fin n) :
    valueBasedPayment I I.cost P₀ vstar i ≤ voterSatisfaction I I.cost i P₀ / k := by sorry

end MixedPB
