-- Prove2me | Theorems.hex_ab.hex_03.Thm_MixedPB_greedy_rules_neutral
-- name    : MixedPB.greedy_rules_neutral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:07:32.639478+00:00
-- url     : https://prove2.me/theorems/ab038589-76eb-5434-884f-6f9ca2694632
-- title:
--   Greedy, Greedy-CC and Value-Greedy are neutral
-- statement:
--   Let $I$ and $I'$ be two participatory budgeting instances on the same voters and the same set of projects, related by a relabeling of the projects. There is a bijection $\sigma:P\to P$ with
--   $$
--   A'_i=\sigma(A_i)\quad\text{for every voter } i,\qquad c'(\sigma(p))=c(p)\quad\text{for every project } p .
--   $$
--   Fix a budget $B$, a pre-selected set $P_0$ and a set $T$. Then, for every tie-breaking:
--
--   1. if $T$ is an outcome of Greedy (either variant) on $I$ from $P_0$, then $\sigma(T)$ is an outcome of the same variant on $I'$ from $\sigma(P_0)$;
--   2. if $T$ is a Greedy-CC outcome on $I$ from $P_0$, then $\sigma(T)$ is a Greedy-CC outcome on $I'$ from $\sigma(P_0)$;
--   3. for satisfaction functions related by $\mu'(\sigma(p))=\mu(p)$, if $T$ is a Value-Greedy outcome for $\mu$ on $I$, then $\sigma(T)$ is one for $\mu'$ on $I'$.
--
--   All with the same budget $B$. In other words these rules are **neutral**: they treat projects only through their supporters and costs, not their names. Applying the statement to $\sigma^{-1}$ gives the converse implications.
--
--   **Formalization Note** The relabeling is `σ : P ≃ P` with `I'.approvals i = (I.approvals i).map σ.toEmbedding` and `I'.cost (σ p) = I.cost p`; relabeled sets are `S.map σ.toEmbedding`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Greedy), Section 3 (early-stopping Greedy), Appendix E (Greedy Chamberlin-Courant), Section 7.2 (Greedy by value for money).

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy

namespace MixedPB

theorem greedy_rules_neutral {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (σ : P ≃ P)
    (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
    (hcost : ∀ p, I'.cost (σ p) = I.cost p) (B : ℝ) (P₀ T : Finset P) :
    (∀ v : GreedyVariant, IsGreedyOutcome I v B P₀ T →
      IsGreedyOutcome I' v B (P₀.map σ.toEmbedding) (T.map σ.toEmbedding)) ∧
    (IsGreedyCCOutcome I B P₀ T →
      IsGreedyCCOutcome I' B (P₀.map σ.toEmbedding) (T.map σ.toEmbedding)) ∧
    (∀ μ μ' : P → ℝ, (∀ p, μ' (σ p) = μ p) → IsValueGreedyOutcome I μ B P₀ T →
      IsValueGreedyOutcome I' μ' B (P₀.map σ.toEmbedding) (T.map σ.toEmbedding)) := by sorry

end MixedPB
