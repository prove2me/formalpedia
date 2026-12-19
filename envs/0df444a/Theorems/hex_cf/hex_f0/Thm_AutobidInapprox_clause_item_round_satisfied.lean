-- Prove2me | Theorems.hex_cf.hex_f0.Thm_AutobidInapprox_clause_item_round_satisfied
-- name    : AutobidInapprox.clause_item_round_satisfied
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:03:09.829701+00:00
-- url     : https://prove2.me/theorems/cff0d25f-5b86-569b-a53f-357780480bea
-- title:
--   A satisfied clause item yields revenue exactly $1$
-- statement:
--   This is the completeness counterpart of the clause-item bound in the proof of Theorem 4.5: a clause whose active label is set contributes revenue exactly $1$.
--
--   In the reduction of Section 4.1 the clause autobidder $C$ competes for a single clause item $j$ with the label autobidders $a\in A$ active in that clause. $C$ values the item at $1+\epsilon$, each active label values it at $1/M$, and no other autobidder values it.
--
--   **Statement.** Let $\epsilon>0$ and $M\ge1$, and consider one round with multipliers $m_i\in[1,M]$. Let $x$ be an allocation of $j$ to top bidders that allocates $j$ fully. If some active label $a\in A$ uses the maximal multiplier $m_a=M$, then $C$ wins the whole item, $x_C=1$, and the revenue from the item is exactly
--   $$
--   \sum_i x_i\,p_{ij} = \max_{i\neq C} m_i v_{ij} = 1 .
--   $$
--
--   Together with the upper bound of `clause_item_round` (revenue at most $1$ in every round), this shows that each satisfied clause contributes exactly $1$. Hence a labeling satisfying $\mathrm{OPT}(\mathcal C)$ clauses, with the corresponding labels set to $M$, yields revenue at least $\mathrm{OPT}(\mathcal C)$ from the clause items, as used at the end of the proof of Theorem 4.5.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.5 (pp. 32-33, completeness: Revenue(m) ≥ OPT(C)), Section 4.1 clause autobidder interaction (p. 20)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Satisfied clause item in one round** (arXiv:2602.09110v1, proof of Theorem 4.5, p. 33,
completeness: a clause whose active label is set contributes revenue `1`). In the setting of
`clause_item_round`, if some label autobidder `a ∈ A` active in the clause uses the maximal
multiplier `M`, then the clause autobidder `C` wins the clause item and pays exactly `1` for it. -/
theorem clause_item_round_satisfied {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (j : S)
    (C : N) (A : Finset N) (ε : ℝ) (hε : 0 < ε) (hM : 1 ≤ I.M) (hC : I.val C j = 1 + ε)
    (hCA : C ∉ A) (hA : ∀ a ∈ A, I.val a j = 1 / I.M) (h0 : ∀ i, i ≠ C → i ∉ A → I.val i j = 0)
    (m : N → ℝ) (hm : ∀ i, 1 ≤ m i ∧ m i ≤ I.M) (x : N → ℝ) (hx0 : ∀ i, 0 ≤ x i)
    (htop : ∀ i, 0 < x i → I.IsTopBid m i j) (hsum : ∑ i, x i = 1)
    (a : N) (ha : a ∈ A) (hma : m a = I.M) :
    x C = 1 ∧ ∑ i, x i * I.highestOther m i j = 1 := by
  sorry

end AutobidInapprox
