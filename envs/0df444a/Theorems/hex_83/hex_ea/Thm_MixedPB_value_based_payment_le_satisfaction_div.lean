-- Prove2me | Theorems.hex_83.hex_ea.Thm_MixedPB_value_based_payment_le_satisfaction_div
-- name    : MixedPB.value_based_payment_le_satisfaction_div
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:33:31.701678+00:00
-- url     : https://prove2.me/theorems/83ea6c53-1a30-5e39-b337-d1ee49223d29
-- title:
--   Value-Based charges at most 1/v* per unit of satisfaction
-- statement:
--   **Value-Based pre-allocation charges at most $1/v^*$ per unit of satisfaction.**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$, project costs $c(p)>0$, approval sets $A_i$, supporter sets $N_p$, and positive satisfaction values $\mu(p)>0$. Let $P_0$ be the pre-selected projects. The value of a project is $v(p)=|N_p|\,\mu(p)/c(p)$. For a threshold value $v^*$, the Value-Based method charges voter $i$
--
--   $$
--   \pi_i=\sum_{p\in P_0\cap A_i}\frac{\mu(p)}{\max\{v(p),v^*\}} .
--   $$
--
--   If $v^*>0$, then for every voter $i$
--
--   $$
--   \pi_i\ \le\ \frac{u_i(P_0)}{v^*},\qquad\text{where } u_i(P_0)=\sum_{p\in P_0\cap A_i}\mu(p).
--   $$
--
--   In words, voters pay at most $1/v^*$ per unit of satisfaction for the pre-selected projects. This is the property on which the proof of Theorem 2 rests ("voter spending per unit of utility is bounded in the Value-Based pre-allocation"). In Case 1 of that proof, with cost satisfaction and $|N_p|\le v^*$, it gives spending at most $1/v^*\le1/|N_p|\le1/|N'|$ per unit satisfaction on $P_0$.
--
--   **Formalization Note** Uses `PositiveSatisfaction`, `valueBasedPayment`, and `voterSatisfaction` from the platform definitions.
-- source:
--   arXiv:2606.23320v2, Section 4, proof of Theorem 2, Case 1 (voters funding P0 spend at most 1/v* per unit satisfaction); Section 3, Method 4 (Value-Based)

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

/-- Value-Based pre-allocation charges at most `1 / v*` per unit of satisfaction: for a positive
threshold value `v*`, every voter's Value-Based payment is at most her satisfaction from `P₀`
divided by `v*`. -/
theorem value_based_payment_le_satisfaction_div {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (P₀ : Finset P) (vstar : ℝ)
    (hμ : PositiveSatisfaction I μ) (hv : 0 < vstar) (i : Fin n) :
    valueBasedPayment I μ P₀ vstar i ≤ voterSatisfaction I μ i P₀ / vstar := by sorry

end MixedPB
