-- Prove2me | Theorems.hex_5f.hex_36.Thm_MixedPB_value_greedy_depends_only_on_value_order
-- name    : MixedPB.value_greedy_depends_only_on_value_order
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:13:22.524059+00:00
-- url     : https://prove2.me/theorems/5f36a605-419f-557f-a560-7ac797848392
-- title:
--   Value-Greedy depends only on the order of values for money
-- statement:
--   Let $I$ be a participatory budgeting instance with project costs $c(p)>0$, let $B$ be a budget and $P_0$ a pre-selected set. For an additive, shared satisfaction function $\mu$ (Section 7.2), the generalized Greedy rule (Value-Greedy) repeatedly adds an affordable project of maximum value for money
--   $$
--   v_\mu(p)=\frac{|N_p|\,\mu(p)}{c(p)}
--   $$
--   until no project is affordable. We show that Value-Greedy uses $\mu$ only through the **order** that $v_\mu$ induces on projects:
--
--   1. If two satisfaction functions $\mu,\mu'$ satisfy
--   $$
--   v_\mu(q)\le v_\mu(p)\iff v_{\mu'}(q)\le v_{\mu'}(p)\qquad\text{for all projects }p,q,
--   $$
--   then for every $P^*$, $P^*$ is a Value-Greedy outcome for $\mu$ from $P_0$ (with some tie-breaking) if and only if it is one for $\mu'$.
--   2. In particular, for every constant $k>0$, Value-Greedy with $k\mu$ has exactly the same outcomes as Value-Greedy with $\mu$.
--
--   So rescaling the satisfaction function (for example, measuring cost satisfaction in different currency units) never changes the Greedy outcome. Both the cost satisfaction and the cardinality satisfaction special cases are instances of this principle on equal-cost instances.
--
--   **Formalization Note** Outcomes are the run relation `IsValueGreedyOutcome I μ B P₀ Pstar`, which keeps arbitrary tie-breaking, so the equivalences are between sets of possible outcomes.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.2 (General Satisfaction Functions: Greedy selects by value for money v(p)=|N_p|mu(p)/c(p)).

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy

namespace MixedPB

theorem value_greedy_depends_only_on_value_order {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (P₀ Pstar : Finset P) :
    (∀ μ μ' : P → ℝ,
      (∀ p q, projectValue I μ q ≤ projectValue I μ p ↔
        projectValue I μ' q ≤ projectValue I μ' p) →
      (IsValueGreedyOutcome I μ B P₀ Pstar ↔ IsValueGreedyOutcome I μ' B P₀ Pstar)) ∧
    (∀ (μ : P → ℝ) (k : ℝ), 0 < k →
      (IsValueGreedyOutcome I (fun p => k * μ p) B P₀ Pstar ↔
        IsValueGreedyOutcome I μ B P₀ Pstar)) := by sorry

end MixedPB
