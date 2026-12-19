-- Prove2me | Theorems.hex_5a.hex_a2.Thm_MixedPB_mes_rate_ge_inv_value
-- name    : MixedPB.mes_rate_ge_inv_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:16:38.772057+00:00
-- url     : https://prove2.me/theorems/5aa28242-ea60-5ca2-b1ff-6f7fa9947389
-- title:
--   MES rate ≥ 1/v(q), attained when supporters can pay equal shares
-- statement:
--   **The MES price of a project is at least the inverse of its value for money, with equality when its supporters can split its cost equally.**
--
--   Let $I$ be a participatory budgeting instance with additive satisfaction $\mu(p)>0$ (Section 7.2). Consider any MES state with remaining voter budgets $(b_i)$, and a project $q$ with supporters $N_q$ and value $v(q)=|N_q|\mu(q)/c(q)$. Recall that $\rho\ge0$ is an MES rate of $q$ if
--
--   $$
--   \sum_{i\in N_q}\min\bigl(b_i,\rho\,\mu(q)\bigr)=c(q).
--   $$
--
--   Then:
--
--   1. every MES rate $\rho$ of $q$ satisfies $\rho\ge 1/v(q)$;
--   2. if every supporter can pay the equal share, $b_i\ge c(q)/|N_q|$ for all $i\in N_q$, then $1/v(q)$ is the least MES rate of $q$, and each supporter pays exactly $c(q)/|N_q|$.
--
--   MES selects "the project that can be bought by its supporters while minimizing the maximum payment per unit satisfaction" (Section 2). The result identifies the best possible price $1/v(q)$, attained exactly when no supporter's budget binds. This is the quantity compared with the threshold $1/v^*$ in the Value-Based analysis (Theorems 2 and 5).
--
--   **Formalization Note** `MESRate` and `IsLeastMESRate` are the rate predicates of the MES definition module. `projectValue I μ q` is $v(q)$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), MES definition (Section 2, PDF p. 4) and general satisfaction (Section 7.2, PDF p. 17: rho(p) from sum_{N_p} min(b_i, rho(p) mu(p)) = c(p), v(p) = |N_p| mu(p)/c(p))

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

theorem mes_rate_ge_inv_value {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ)
    (s : MESState n P) (q : P) :
    (∀ σ, MESRate I μ s q σ → 1 / projectValue I μ q ≤ σ) ∧
    ((∀ i ∈ supporters I q, I.cost q / (supporters I q).card ≤ s.remaining i) →
      IsLeastMESRate I μ s q (1 / projectValue I μ q)) := by sorry

end MixedPB
