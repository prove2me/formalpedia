-- Prove2me | Theorems.hex_4a.hex_bd.Thm_MixedPB_bos_unequal_budgets_selects_lower_support
-- name    : MixedPB.bos_unequal_budgets_selects_lower_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:01:07.665028+00:00
-- url     : https://prove2.me/theorems/4abdc257-ca17-55c4-a275-c69af79980ee
-- title:
--   With unequal budgets BOS may be forced to select a lower-support project
-- statement:
--   With unequal voter budgets, such as those produced by a pre-allocation method in the mixed framework, BOS can be *forced* to select a project with strictly fewer supporters than another fitting project, even in a multiwinner setting with unit costs. This contrasts with the equal-budget case, where BOS always selects a fitting project of maximum support.
--
--   Consider $n=3$ voters, budget $B=2$, and two unit-cost projects:
--   1. $p$, approved by voter $1$;
--   2. $q$, approved by voters $2$ and $3$.
--
--   Let the voter budgets be $b=(1,\tfrac1{10},\tfrac1{10})$, for instance because voters $2$ and $3$ have already paid for pre-selected projects, and let nothing be selected yet. Both projects fit into the budget, and $|N_p|=1<2=|N_q|$. Then:
--   - $p$ is $(1,1)$-affordable with ratio $\rho/\alpha=1$, and this ratio is minimal among all fitting projects and all affordability parameters, so BOS can select $p$;
--   - every BOS step from this state selects $p$.
--
--   The supporters of $q$ hold only $\tfrac15$ in total, so every way of buying $q$ has ratio at least
--   $$
--   \frac1{|N_q|\cdot\min(1,\tfrac15)}=\frac52>1.
--   $$
--
--   **Formalization Note** "BOS can select $p$" and "every BOS step selects $p$" are stated through the hypotheses of the `step` constructor of `BOSRun` (fit, $(\alpha,\rho)$-affordability, minimality of $\rho/\alpha$). The lower bound is `MixedPB.bos_ratio_lower_bound_by_supporter_money`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (BOS adapted to the mixed-rules framework: voter budgets from a pre-allocation method).

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem bos_unequal_budgets_selects_lower_support :
    ∃ (I : Instance 3 (Fin 2)) (b : Fin 3 → ℝ) (p q : Fin 2),
      (∀ r, I.cost r = 1) ∧ (∀ i, 0 ≤ b i) ∧
      AffordableAt I I.budget ∅ p ∧ AffordableAt I I.budget ∅ q ∧
      (supporters I p).card < (supporters I q).card ∧
      (∃ α ρ, BOSAffordable I b p α ρ ∧
        ∀ r α' ρ', AffordableAt I I.budget ∅ r → BOSAffordable I b r α' ρ' → ρ / α ≤ ρ' / α') ∧
      ∀ p' α ρ, AffordableAt I I.budget ∅ p' → BOSAffordable I b p' α ρ →
        (∀ r α' ρ', AffordableAt I I.budget ∅ r → BOSAffordable I b r α' ρ' →
          ρ / α ≤ ρ' / α') → p' = p := by sorry

end MixedPB
