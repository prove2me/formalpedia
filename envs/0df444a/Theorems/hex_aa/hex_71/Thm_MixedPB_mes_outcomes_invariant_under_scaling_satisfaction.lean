-- Prove2me | Theorems.hex_aa.hex_71.Thm_MixedPB_mes_outcomes_invariant_under_scaling_satisfaction
-- name    : MixedPB.mes_outcomes_invariant_under_scaling_satisfaction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:37:36.928169+00:00
-- url     : https://prove2.me/theorems/aa71607d-976d-5280-8b38-915c1bc35a81
-- title:
--   MES outcomes are invariant under rescaling the satisfaction function
-- statement:
--   Let $I$ be a participatory budgeting instance, let $\mu$ be an additive, shared satisfaction function (Section 7.2), and let $t>0$. Consider the Method of Equal Shares for $\mu$, started from a pre-selected set $P_0$ with initial voter budgets $(b_i)_{i\in N}$. In each step it selects an affordable project $p$ minimizing the rate $\rho(p)$ defined by
--   $$
--   \sum_{i\in N_p}\min\bigl(b_i,\ \rho(p)\,\mu(p)\bigr)=c(p),
--   $$
--   and each supporter pays $\min(b_i,\rho(p)\mu(p))$. Then, for every $P^*$,
--   $$
--   P^* \text{ is an MES outcome for } t\mu \iff P^* \text{ is an MES outcome for } \mu ,
--   $$
--   including every tie-breaking, from the same $P_0$ and budgets $(b_i)$.
--
--   Rescaling the satisfaction function rescales every rate by $1/t$. So it changes neither which projects attain the minimum rate nor the payments $\min(b_i,\rho\,\mu(p))$, and MES (with any pre-allocation that determines the initial budgets independently of the scale) does not depend on the unit in which satisfaction is measured.
--
--   **Formalization Note** Outcomes are `IsMESOutcome I μ P₀ b Pstar`: a terminal state of an arbitrary MES run (all tie-breakings retained). The scaled function is `fun q => t * μ q`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.2 (MES for general satisfaction: select p with lowest rho(p) from sum min(b_i, rho(p) mu(p)) = c(p)); MES as in Section 2.

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem mes_outcomes_invariant_under_scaling_satisfaction {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (t : ℝ) (ht : 0 < t) (P₀ : Finset P) (b : Fin n → ℝ)
    (Pstar : Finset P) :
    IsMESOutcome I (fun q => t * μ q) P₀ b Pstar ↔ IsMESOutcome I μ P₀ b Pstar := by sorry

end MixedPB
