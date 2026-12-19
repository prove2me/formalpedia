-- Prove2me | Theorems.hex_8d.hex_56.Thm_MixedPB_value_based_singleton_cost_payment
-- name    : MixedPB.value_based_singleton_cost_payment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:59:36.004298+00:00
-- url     : https://prove2.me/theorems/8d56e80c-8323-5683-a42d-4e4d8ef23005
-- title:
--   Value-Based payments for a single pre-selected project
-- statement:
--   Closed form of the **Value-Based** stage-(1) payments when a single project is pre-selected, under cost satisfaction.
--
--   Let $I$ be a participatory budgeting instance with cost satisfaction ($\mu=c$), let $P_0=\{p\}$ consist of a single pre-selected project with supporter set $N_p$, and let $v^*$ be a threshold value. Under cost satisfaction the value of $p$ is $v(p)=|N_p|\,c(p)/c(p)=|N_p|$. The Value-Based payment of voter $i$ is then
--
--   $$
--   \pi_i=\begin{cases}\dfrac{c(p)}{\max(|N_p|,\,v^*)} & \text{if } i\in N_p,\\[2mm] 0 & \text{otherwise.}\end{cases}
--   $$
--
--   This makes explicit the remark in Appendix F, before Proposition 10: "the value of $\alpha_v$ is the same for every instance in $\mathcal I$, as our assumptions contain all of the information required to compute the outcome of the Value-Based method". The stage-(1) payments depend only on $N_p$, $c(p)$ and $v^*$. The rebalancing in stage (2) depends only on these payments and the MES budget, so the minimum voter budget share $\alpha_v$ is determined by the same data.
--
--   **Formalization Note** `valueBasedPayment I I.cost {p} vstar` is the payment profile of Definition 7 (Value-Based) with $\mu=c$. The formula holds for every real $v^*$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix F (PDF p. 33), remark before Proposition 10 that alpha_v is determined by N, N_p, v* and B_MES; Value-Based payments from Section 4 (Definition 7)

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

theorem value_based_singleton_cost_payment {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (p : P) (vstar : ℝ) (i : Fin n) :
    valueBasedPayment I I.cost {p} vstar i =
      if i ∈ supporters I p then
        I.cost p / max ((supporters I p).card : ℝ) vstar
      else 0 := by sorry

end MixedPB
