-- Prove2me | Theorems.hex_c8.hex_33.Thm_AutobidInapprox_existence_single_item
-- name    : AutobidInapprox.existence_single_item
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:23:55.467407+00:00
-- url     : https://prove2.me/theorems/c8330ef3-5879-5add-a98b-4fb27ad00d91
-- title:
--   Existence of autobidding equilibria for a single item (Proposition 2.4, special case)
-- statement:
--   Proposition 2.4 (Filos-Ratsikas et al. 2024; Li and Tang 2024) asserts that an autobidding equilibrium always exists. For general instances this is a fixed-point argument. This theorem gives an explicit equilibrium in the special case of a **single item**.
--
--   Let $I$ be a plain autobidding instance (no reserve prices and no signals) with a finite set of autobidders $N$, a single item, nonnegative values $v_i\ge0$, and multiplier cap $M\ge1$. Let $w\in N$ be an autobidder with a highest value, $v_w\ge v_i$ for all $i$. Then
--   $$m_i=\begin{cases}M,& i=w,\\ 1,& i\ne w,\end{cases}\qquad x_i=\begin{cases}1,& i=w,\\ 0,& i\ne w,\end{cases}$$
--   is an autobidding equilibrium.
--
--   In this equilibrium the winner pays the second highest value $\max_{i\ne w}v_i\le v_w$. The losers, who obtain nothing, satisfy maximal pacing trivially, because their value and payment are both $0$.
--
--   **Formalization Note** The single item is `Fin 1`, and the standing assumptions are `Instance.Valid` and `Instance.NoReserve`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Proposition 2.4 (p. 8) and Definition 2.1 (p. 8); the explicit single-item construction is ours

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

namespace AutobidInapprox

/-- **Existence for a single item** (special case of Proposition 2.4, arXiv:2602.09110v1, p. 8).
Let `I` be a plain instance (no reserve prices, no signals) with nonnegative values and `M ≥ 1`,
consisting of a single item. If autobidder `w` has a highest value for the item, then setting
`m_w = M`, `m_i = 1` for `i ≠ w`, and giving the whole item to `w` is an autobidding equilibrium;
`w` pays the second highest value. -/
theorem existence_single_item {N : Type} [Fintype N] [DecidableEq N]
    (I : Instance N (Fin 1)) (hV : I.Valid) (hNR : I.NoReserve) (w : N)
    (hw : ∀ i, I.val i 0 ≤ I.val w 0) :
    I.IsEquilibrium (fun i => if i = w then I.M else 1) (fun i _ => if i = w then 1 else 0) := by
  sorry

end AutobidInapprox
