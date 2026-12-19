-- Prove2me | Theorems.hex_a6.hex_10.Thm_MixedPB_voter_specific_value_based_payment_feasible
-- name    : MixedPB.voter_specific_value_based_payment_feasible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:37:42.538304+00:00
-- url     : https://prove2.me/theorems/a6101e2c-6f4e-5edd-980f-5e18db25bb18
-- title:
--   Voter-specific Value-Based payments are feasible and below Equal-Split
-- statement:
--   **Value-Based payments with voter-specific thresholds are feasible**, and each voter pays at most the Equal-Split amount.
--
--   Let $I$ be a participatory budgeting instance with positive satisfaction values $\mu(q)>0$ and values $v(q)=|N_q|\mu(q)/c(q)$. Let $P_0$ be a set of pre-selected projects, and let $(w_i)_{i\in N}$ be arbitrary per-voter thresholds, for instance the voter-specific threshold values $v^*_i$ of Appendix C. Define
--
--   $$
--   \pi_i=\sum_{q\in P_0\cap A_i}\frac{\mu(q)}{\max\{v(q),w_i\}} .
--   $$
--
--   Then:
--
--   1. $(\pi_i)$ is a feasible payment profile for $P_0$: $\pi_i\ge 0$ for all $i$, and $\sum_{i\in N}\pi_i\le c(P_0)$;
--   2. for every voter, $\pi_i\le\sum_{q\in P_0\cap A_i}c(q)/|N_q|$, the Equal-Split payment.
--
--   Part 2 is why, as Appendix C notes, the minimum voter budget share obtained with voter-specific thresholds "will be bounded from above by $\alpha_{\text{Equal-Split}}$". Part 1 shows that the payment profile used in [Theorem 2 with voter-specific thresholds](p2m:theorem/8dd7624d-0fae-5107-87ff-34e0f6931055) is always a valid stage-(1) pre-allocation.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix C (PDF p. 31): voter-specific threshold values; Section 4 / 7.2 Value-Based payments mu(p)/max{v(p), v*}

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

theorem voter_specific_value_based_payment_feasible {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (P₀ : Finset P)
    (w : Fin n → ℝ) :
    PaymentFeasible I P₀
      (fun i => ∑ q ∈ P₀ ∩ I.approvals i, μ q / max (projectValue I μ q) (w i)) ∧
    ∀ i, (∑ q ∈ P₀ ∩ I.approvals i, μ q / max (projectValue I μ q) (w i)) ≤
      ∑ q ∈ P₀ ∩ I.approvals i, I.cost q / ((supporters I q).card : ℝ) := by sorry

end MixedPB
