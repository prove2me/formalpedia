-- Prove2me | Theorems.hex_bb.hex_be.Thm_AutobidInapprox_clause_item_round
-- name    : AutobidInapprox.clause_item_round
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:19:33.403639+00:00
-- url     : https://prove2.me/theorems/bbbe5712-de79-5a70-8063-aefc8b8cc749
-- title:
--   Clause item in one round of a second-price sequence
-- statement:
--   This is the per-round clause bound behind the revenue estimate (16) in the proof of Theorem 4.5.
--
--   Fix one round of a second-price sequence with multipliers $m_i\in[1,M]$, where $M\ge 1$. Consider a clause item $j$ and three kinds of autobidder:
--
--   1. the clause autobidder $C$, which values $j$ at $1+\varepsilon$ with $\varepsilon>0$;
--   2. the label autobidders $a\in A$ active in the clause ($C\notin A$), each valuing $j$ at $1/M$;
--   3. everyone else, who values $j$ at $0$.
--
--   Let the fractions $x_i\ge 0$ satisfy $\sum_i x_i=1$, and suppose only top bidders receive a positive fraction. Then
--
--   1. $C$ receives the whole item: $x_C=1$ and $x_i=0$ for $i\ne C$;
--   2. the revenue from $j$, namely $\sum_i x_i\,p_{i}$ with $p_i=\max_{i'\ne i} m_{i'}v_{i'j}$, satisfies
--   $$\sum_i x_i\,p_i\;=\;\max\Bigl(0,\ \max_{a\in A}\frac{m_a}{M}\Bigr)\;\le\;1;$$
--   3. if every active label has multiplier $m_a<2$, then
--   $$\sum_i x_i\,p_i\;\le\;\frac{2}{M}.$$
--
--   Summed over the clauses and averaged over rounds, this gives the bound in (16): the clause contributes at most $2/M$ unless one of its labels is activated (multiplier at least $2$).
--
--   **Formalization Note** The statement is per round and per item. The allocation of $j$ is given as the vector $(x_i)_i$, and the price is the platform's `highestOther` (Definition 4.1, Item 2).
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 4.1 (clause autobidder interaction, p. 20) and proof of Theorem 4.5, p. 32, eq. (16)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

noncomputable section
open Classical

namespace AutobidInapprox
/-- **Clause item in one round** (arXiv:2602.09110v1, proof of Theorem 4.5, p. 32, the clause
term of (16)). The clause autobidder `C` values the clause item `j` at `1 + ε`, every label
autobidder `a ∈ A` active in the clause values it at `1/M`, and nobody else values it. In any round
with multipliers in `[1, M]`, any allocation of `j` to top bidders that allocates it fully gives `j`
entirely to `C`, and the revenue from `j` is at most `1`, and at most `2/M` when every active label
has multiplier below `2`. -/
theorem clause_item_round {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (j : S) (C : N)
    (A : Finset N) (ε : ℝ) (hε : 0 < ε) (hM : 1 ≤ I.M) (hC : I.val C j = 1 + ε) (hCA : C ∉ A)
    (hA : ∀ a ∈ A, I.val a j = 1 / I.M) (h0 : ∀ i, i ≠ C → i ∉ A → I.val i j = 0)
    (m : N → ℝ) (hm : ∀ i, 1 ≤ m i ∧ m i ≤ I.M) (x : N → ℝ) (hx0 : ∀ i, 0 ≤ x i)
    (htop : ∀ i, 0 < x i → I.IsTopBid m i j) (hsum : ∑ i, x i = 1) :
    x C = 1 ∧ (∀ i, i ≠ C → x i = 0) ∧ ∑ i, x i * I.highestOther m i j ≤ 1 ∧
      ((∀ a ∈ A, m a < 2) → ∑ i, x i * I.highestOther m i j ≤ 2 / I.M) := by sorry

end AutobidInapprox
