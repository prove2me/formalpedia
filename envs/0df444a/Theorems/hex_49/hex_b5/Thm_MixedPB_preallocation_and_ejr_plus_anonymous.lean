-- Prove2me | Theorems.hex_49.hex_b5.Thm_MixedPB_preallocation_and_ejr_plus_anonymous
-- name    : MixedPB.preallocation_and_ejr_plus_anonymous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:55:56.125744+00:00
-- url     : https://prove2.me/theorems/49b5eb6b-f193-5af1-a8b0-fd519ce49d6b
-- title:
--   Rebalancing, Value-Based pre-allocation and EJR+ are anonymous
-- statement:
--   Let $I$ and $I'$ be participatory budgeting instances on the same voters and projects, with the same costs and the same budget, whose ballots differ by a relabeling of the voters: $A'_i=A_{\tau(i)}$ for a permutation $\tau$ of $N$. Let $\mu$ be a satisfaction function, $B_{MES}$ an MES budget, and $P_0, T$ sets of projects. Then:
--
--   1. **Rebalancing is permutation-equivariant** (Definition 7, stage 2): for every share $\alpha$, payments $\pi$ and budgets $b$, the profile $(b_{\tau(i)})_i$ rebalances $(\pi_{\tau(i)})_i$ iff $(b_i)_i$ rebalances $(\pi_i)_i$.
--   2. **The Value-Based threshold is anonymous**: $v$ is a threshold value for $I'$ iff it is one for $I$.
--   3. **Value-Based payments are equivariant**: voter $i$'s payment in $I'$ equals voter $\tau(i)$'s payment in $I$, for any threshold $v$:
--   $$
--   \pi'_i=\sum_{p\in A'_i\cap P_0}\frac{\mu(p)}{\max\{v(p),v\}}=\pi_{\tau(i)} .
--   $$
--   4. **EJR+ is anonymous**: for every $\alpha$, $T$ satisfies $\alpha$-budget EJR+ up to any project in $I'$ iff it does in $I$.
--
--   Combined with the anonymity of MES, this shows that the mixed rule $\mathrm{MES}^{\text{Value-Based}}$ and its proportionality axiom treat voters symmetrically. Relabeling voters relabels their payments and budgets and leaves the outcomes, and the guarantee, unchanged.
--
--   **Formalization Note** The relabeling is `τ : Fin n ≃ Fin n` with `I'.approvals i = I.approvals (τ i)`, `I'.cost = I.cost`, `I'.budget = I.budget`. Rebalancing only involves the instance budget, so part 1 is stated for one instance.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definition 7 (rebalancing process), Section 4 (Value-Based pre-allocation, threshold value), Definition 3 (alpha-budget EJR+ up to any project).

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

namespace MixedPB

theorem preallocation_and_ejr_plus_anonymous {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (τ : Fin n ≃ Fin n)
    (happ : ∀ i, I'.approvals i = I.approvals (τ i)) (hcost : I'.cost = I.cost)
    (hbud : I'.budget = I.budget) (μ : P → ℝ) (B_MES : ℝ) (P₀ T : Finset P) :
    (∀ (α : ℝ) (π b : Fin n → ℝ),
      IsRebalanced I α (fun i => π (τ i)) (fun i => b (τ i)) ↔ IsRebalanced I α π b) ∧
    (∀ v, IsThresholdValue I' μ B_MES P₀ v ↔ IsThresholdValue I μ B_MES P₀ v) ∧
    (∀ v i, valueBasedPayment I' μ P₀ v i = valueBasedPayment I μ P₀ v (τ i)) ∧
    (∀ α, EJRPlus I' α T ↔ EJRPlus I α T) := by sorry

end MixedPB
