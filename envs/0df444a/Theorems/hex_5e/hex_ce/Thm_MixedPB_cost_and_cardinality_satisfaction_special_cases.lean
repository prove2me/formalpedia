-- Prove2me | Theorems.hex_5e.hex_ce.Thm_MixedPB_cost_and_cardinality_satisfaction_special_cases
-- name    : MixedPB.cost_and_cardinality_satisfaction_special_cases
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:14:49.672535+00:00
-- url     : https://prove2.me/theorems/5ece9cdf-4a26-5f26-baa4-2ef5df25b6c0
-- title:
--   Cost and cardinality satisfaction as special cases of additive satisfaction
-- statement:
--   **Cost and cardinality satisfaction are special cases of the general additive satisfaction model** of Section 7.2.
--
--   In the general model, a common satisfaction value $\mu(p)>0$ is attached to each project. A voter $i$ obtains $\mu_i(S)=\sum_{p\in S\cap A_i}\mu(p)$ from a set $S$, and the value (for money) of $p$ is $v(p)=|N_p|\,\mu(p)/c(p)$. For every participatory budgeting instance $I$:
--
--   1. **Cost satisfaction** $\mu=c$ is a positive satisfaction function, with
--   $$
--   v(p)=|N_p|,\qquad \mu_i(S)=c(S\cap A_i),\qquad \sum_{i\in N}\mu_i(S)=uw(S).
--   $$
--   2. **Cardinality satisfaction** $\mu\equiv 1$ is a positive satisfaction function, with
--   $$
--   v(p)=\frac{|N_p|}{c(p)},\qquad \mu_i(S)=|S\cap A_i| .
--   $$
--
--   The paper observes that "cost satisfaction functions are a special case of this model, but that it also captures many other functions, such as the cardinality satisfaction function, which assigns a satisfaction of $1$ to every approved project". Under cost satisfaction, the general rules therefore reduce to the cost-based ones of Sections 2–5. In particular, "highest value for money" in the general Greedy is "largest number of supporters", and the Value-Based payments use $v(p)=|N_p|$.
--
--   **Formalization Note** `voterSatisfaction I μ i S` is $\mu_i(S)$, `projectValue I μ p` is $v(p)$, and `costSatisfaction`/`welfare` are the cost-satisfaction notions of the instance module.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Section 7.2 General Satisfaction Functions (PDF p. 17): additive satisfaction, value v(p) = |N_p| mu(p)/c(p), cost and cardinality satisfaction as special cases

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

theorem cost_and_cardinality_satisfaction_special_cases {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P) :
    PositiveSatisfaction I I.cost ∧
    (∀ p, projectValue I I.cost p = (supporters I p).card) ∧
    (∀ i S, voterSatisfaction I I.cost i S = costSatisfaction I i S) ∧
    (∀ S, ∑ i, voterSatisfaction I I.cost i S = welfare I S) ∧
    PositiveSatisfaction I (fun _ => 1) ∧
    (∀ p, projectValue I (fun _ => 1) p = (supporters I p).card / I.cost p) ∧
    (∀ i S, voterSatisfaction I (fun _ => 1) i S = ((S ∩ I.approvals i).card : ℝ)) := by sorry

end MixedPB
