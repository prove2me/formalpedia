-- Prove2me | Theorems.hex_b5.hex_23.Thm_MixedPB_greedy_rules_anonymous
-- name    : MixedPB.greedy_rules_anonymous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:51:16.984557+00:00
-- url     : https://prove2.me/theorems/b5234fb9-81a4-52d9-a933-64a4827afdad
-- title:
--   Greedy, Greedy-CC and Value-Greedy are anonymous
-- statement:
--   Let $I$ and $I'$ be two participatory budgeting instances on the same voters $N=\{1,\dots,n\}$ and projects, with the same costs, whose ballots differ only by a relabeling of the voters: there is a permutation $\tau$ of $N$ with
--   $$
--   A'_i=A_{\tau(i)}\qquad\text{for every voter } i .
--   $$
--   Fix a budget $B$, a pre-selected set $P_0$ and a set $T$. Then:
--
--   1. for both Greedy variants, $T$ is a Greedy outcome on $I'$ iff it is one on $I$;
--   2. $T$ is a Greedy-CC outcome on $I'$ iff it is one on $I$;
--   3. for every satisfaction function $\mu$, $T$ is a Value-Greedy outcome on $I'$ iff it is one on $I$;
--
--   all with budget $B$ from $P_0$ and for every tie-breaking. That is, these rules satisfy **anonymity**: they depend on the profile only through the multiset of ballots. Greedy and Value-Greedy use only the support sizes $|N_p|$. Greedy-CC uses only the number of supporters of $p$ that are not yet represented, which is also invariant under relabeling.
--
--   **Formalization Note** The relabeling is an equivalence `τ : Fin n ≃ Fin n` with `I'.approvals i = I.approvals (τ i)`, and `I'.cost = I.cost`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Greedy), Section 3 (early-stopping Greedy), Appendix E (Greedy Chamberlin-Courant), Section 7.2 (Greedy by value for money).

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy

namespace MixedPB

theorem greedy_rules_anonymous {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (τ : Fin n ≃ Fin n)
    (happ : ∀ i, I'.approvals i = I.approvals (τ i)) (hcost : I'.cost = I.cost)
    (B : ℝ) (P₀ T : Finset P) :
    (∀ v : GreedyVariant, IsGreedyOutcome I' v B P₀ T ↔ IsGreedyOutcome I v B P₀ T) ∧
    (IsGreedyCCOutcome I' B P₀ T ↔ IsGreedyCCOutcome I B P₀ T) ∧
    (∀ μ : P → ℝ, IsValueGreedyOutcome I' μ B P₀ T ↔ IsValueGreedyOutcome I μ B P₀ T) := by sorry

end MixedPB
