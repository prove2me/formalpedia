-- Prove2me | Theorems.hex_97.hex_09.Thm_MixedPB_greedy_rules_invariant_under_change_of_currency
-- name    : MixedPB.greedy_rules_invariant_under_change_of_currency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:41:53.549729+00:00
-- url     : https://prove2.me/theorems/9709205e-95e5-5a51-b848-f69cc25945ba
-- title:
--   Greedy, Greedy-CC and Value-Greedy are invariant under a change of currency
-- statement:
--   Let $I$ and $I'$ be two participatory budgeting instances on the same voters and projects with the same approval ballots, whose costs differ by a common factor $s>0$:
--   $$
--   c'(p)=s\,c(p)\qquad\text{for every project } p .
--   $$
--   For instance, $I'$ is $I$ with costs expressed in another currency. Fix a budget $B$, a pre-selected set $P_0$ and a set $T$. Then, with the budget rescaled to $sB$:
--
--   1. for both variants of Greedy (standard and early stopping), $T$ is a Greedy outcome on $I'$ with budget $sB$ from $P_0$ iff it is one on $I$ with budget $B$;
--   2. $T$ is a Greedy-CC outcome on $I'$ with budget $sB$ iff it is one on $I$ with budget $B$;
--   3. for every satisfaction function $\mu$, $T$ is a Value-Greedy outcome for $\mu$ on $I'$ with budget $sB$ iff it is one on $I$ with budget $B$.
--
--   All three equivalences hold for every tie-breaking. So these greedy-type rules are invariant under a change of currency. Affordability, $c(S)+c(p)\le B$, is preserved after scaling both sides by $s$. Greedy ranks by support, which does not involve costs. The Greedy-CC scores and the values for money are all divided by the same factor $s$, so their order is unchanged.
--
--   **Formalization Note** The two instances are related by `I'.approvals = I.approvals` and `∀ p, I'.cost p = s * I.cost p`; the instance budgets themselves play no role in the run relations, which use the explicit budget argument.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Greedy), Section 3 (early-stopping Greedy), Appendix E (Greedy Chamberlin-Courant) and Section 7.2 (Greedy by value for money).

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy

namespace MixedPB

theorem greedy_rules_invariant_under_change_of_currency {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (s : ℝ) (hs : 0 < s) (happ : I'.approvals = I.approvals)
    (hcost : ∀ p, I'.cost p = s * I.cost p) (B : ℝ) (P₀ T : Finset P) :
    (∀ v : GreedyVariant,
      IsGreedyOutcome I' v (s * B) P₀ T ↔ IsGreedyOutcome I v B P₀ T) ∧
    (IsGreedyCCOutcome I' (s * B) P₀ T ↔ IsGreedyCCOutcome I B P₀ T) ∧
    (∀ μ : P → ℝ,
      IsValueGreedyOutcome I' μ (s * B) P₀ T ↔ IsValueGreedyOutcome I μ B P₀ T) := by sorry

end MixedPB
